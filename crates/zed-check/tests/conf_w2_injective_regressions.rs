//! Dedicated `#1077` regressions for `@injective`, `@bijective`, and `@unique`
//! body/obligation verification (`CONF-P0-W2` Claim 1):
//! - Bare `@injective` / `@bijective` annotations never self-certify as `Proved`;
//!   unverified, colliding, circular, or non-bijective bodies grade `Assumed` and
//!   keep `| #collision` on `.rekey(...)` while emitting `E_REMAP_UNPROVED_INJECTIVE`.
//! - `check_unit_obligations` discharges `@injective` / `@bijective` declarations as
//!   `Proved`, `Refuted` (concrete 2-point witness), or `Open`.
//! - Bare non-transactional `@unique(field)` on a struct is refused (`Assumed`),
//!   while `@unique(field, #transactional)` succeeds carrying `| #collision` and
//!   returns `#collision` at runtime when distinct rows share the field.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_check::obligations::{
    AlgebraicClaimKind, CheckBuildPolicy, E_OBLIGATION_REFUTED, E_OBLIGATION_UNPROVED,
    ObligationsReport, SurfaceObligationKind, check_unit_obligations,
};
use zed_check::{
    E_REMAP_UNPROVED_INJECTIVE, check_module_source, collect_injective_annots,
    elaborate_module_source,
};
use zed_domains::FacetProofGrade;
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::ExprId;
use zed_syntax::parse_module;
use zed_types::format_type;

type TestRes = Result<(), Box<dyn Error>>;

fn parse_and_check_obligations(
    src: &str,
    policy: CheckBuildPolicy,
) -> Result<ObligationsReport, Box<dyn Error>> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    Ok(check_unit_obligations(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        Some(src),
        policy,
    ))
}

#[test]
fn claim1_fake_injective_const_counterexample_refused_and_keeps_collision() -> TestRes {
    let src = r#"
@injective
f(k: int) -> int = 0;

bad_omit() -> Map(int, int) = Map((1, 10), (2, 11)).rekey(f);
bad_with_atom() -> Map(int, int) | #collision = Map((1, 10), (2, 11)).rekey(f);
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(resolved.errors.is_empty(), "resolve: {:?}", resolved.errors);

    // `f` MUST grade `Assumed` (never `Proved`).
    let annots = collect_injective_annots(&parsed.arena, &parsed.top_decls, &resolved, &interner);
    assert_eq!(annots.len(), 1);
    let info = annots.values().next().ok_or("missing f annot")?;
    assert_eq!(info.grade, FacetProofGrade::Assumed);
    assert!(!info.bijective);

    // Both `.rekey(f)` calls emit `E_REMAP_UNPROVED_INJECTIVE`, keep `may_collide == true`,
    // and retain `#collision` in the inferred call expression type.
    let unproved_count = typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == E_REMAP_UNPROVED_INJECTIVE)
        .count();
    assert_eq!(
        unproved_count,
        2,
        "expected E_REMAP_UNPROVED_INJECTIVE on both rekey sites: {:?}",
        typed.diags.as_slice()
    );
    let mut plan_count = 0usize;
    for (raw_eid, &expr_ty) in typed.expr_types.iter() {
        if let Some(plan) = typed.remap_plan(ExprId(raw_eid)) {
            plan_count += 1;
            assert!(plan.may_collide, "unproved rekey plan must set may_collide");
            assert!(plan.cert.is_none(), "unproved rekey must not attach a cert");
            let formatted = format_type(&typed.arena, &interner, expr_ty);
            assert!(
                formatted.contains("#collision"),
                "rekey expression type must retain #collision, got `{formatted}`"
            );
        }
    }
    assert_eq!(plan_count, 2);

    // Surface obligations MUST refute `@injective f(k: int) -> int = 0` with a concrete witness.
    let rep = parse_and_check_obligations(src, CheckBuildPolicy::DEFAULT)?;
    assert!(!rep.is_ok());
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.code == E_OBLIGATION_REFUTED),
        "expected E_OBLIGATION_REFUTED: {:?}",
        rep.diagnostics
    );
    let ob = rep
        .obligations
        .iter()
        .find(|o| o.kind == SurfaceObligationKind::AlgebraicClaim(AlgebraicClaimKind::Injective))
        .ok_or("missing Injective obligation")?;
    assert!(ob.refuted);
    assert!(ob.refutation_witness.is_some());
    Ok(())
}

const NON_PROVED_INJECTIVE_CASES: &[(&str, &str, bool)] = &[
    (
        "even_power",
        "@injective\nsq_pow(k: int) -> int = k ^ 2;\n",
        true,
    ),
    (
        "quadratic_mul",
        "@injective\nsq(k: int) -> int = k * k;\n",
        false,
    ),
    (
        "self_recursive",
        "@injective\nrec(k: int) -> int = rec(k);\n",
        false,
    ),
    (
        "opaque_call",
        "ext(k: int) -> int = k;\n@injective\nwrap(k: int) -> int = ext(k);\n",
        false,
    ),
    (
        "non_surjective_bijective",
        "@bijective\naff2(k: int) -> int = 2 * k + 1;\n",
        false,
    ),
    ("zero_params", "@injective\nzero() -> int = 7;\n", false),
    ("untyped_param", "@injective\nuntyped(k) = k + 1;\n", false),
    (
        "non_exact_collision",
        "@injective\nany_zero(k: CustomTy) -> int = 0;\n",
        false,
    ),
    (
        "union_param_non_exact",
        "@injective\nunion_zero(k: int | bool) -> int = 0;\n",
        false,
    ),
    (
        "method_non_injective",
        "struct Box { v: int }\n@injective\nBox.const_k(k: int) -> int = 0;\n",
        true,
    ),
];

#[test]
fn claim1_non_injective_circular_opaque_and_non_bijective_refused() -> TestRes {
    for &(label, src, expect_refuted) in NON_PROVED_INJECTIVE_CASES {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "{label}: {:?}", parsed.errors);
        let resolved = resolve_unit(
            &parsed.arena,
            &parsed.top_decls,
            &interner,
            &PreludeConfig::default(),
        );
        let annots =
            collect_injective_annots(&parsed.arena, &parsed.top_decls, &resolved, &interner);
        assert_eq!(annots.len(), 1, "{label}: expected 1 annotated fn");
        let info = annots.values().next().ok_or("missing annot")?;
        assert_eq!(
            info.grade,
            FacetProofGrade::Assumed,
            "{label}: must grade Assumed"
        );
        let rep = check_unit_obligations(
            &parsed.arena,
            &parsed.top_decls,
            &interner,
            Some(src),
            CheckBuildPolicy::TOTAL,
        );
        let expected_code = if expect_refuted {
            E_OBLIGATION_REFUTED
        } else {
            E_OBLIGATION_UNPROVED
        };
        assert!(
            rep.diagnostics.iter().any(|d| d.code == expected_code),
            "{label}: expected {expected_code}, got {:?}",
            rep.diagnostics
        );
    }
    Ok(())
}

#[test]
fn claim1_explicit_assume_injective_stays_assumed_and_waives_bijective_open() -> TestRes {
    // Explicit `@assume(#injective)` ALWAYS stays `Assumed`, even on a provably injective body.
    let assumed_src = r#"
@assume(#injective)
@injective
waived(k: int) -> int = k + 1;
bad(m: Map(int, int)) -> Map(int, int) = m.rekey(waived);
"#;
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), assumed_src, &mut interner);
    let annots = collect_injective_annots(&p.arena, &p.top_decls, &r, &interner);
    let info = annots.values().next().ok_or("missing waived annot")?;
    assert_eq!(info.grade, FacetProofGrade::Assumed);
    assert!(
        t.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_REMAP_UNPROVED_INJECTIVE)
    );
    let waived_bij = "@assume(#injective)\n@bijective\naff2(k: int) -> int = 2 * k + 1;\n";
    let rep = parse_and_check_obligations(waived_bij, CheckBuildPolicy::DEFAULT)?;
    assert!(
        rep.is_ok(),
        "waived open bijective should pass default tier: {:?}",
        rep.diagnostics
    );
    Ok(())
}

#[test]
fn claim1_genuine_injective_bijective_and_param_types_proved() -> TestRes {
    let src = r#"
@injective
inc(k: int) -> int = k + 1;

@bijective
neg(k: int) -> int = -k;

@bijective
swap(p: (int, int)) -> (int, int) = (p[1], p[0]);

@injective
id_rat(x: rat) -> rat = x;

@injective
id_bool(b: bool) -> bool = b;

@injective
id_str(s: Utf8String) -> Utf8String = s;

@injective
id_atom(a: #tag) -> #tag = a;

@injective
id_never(n: Never) -> Never = n;

@injective
struct IgnoredStruct { x: int }

use_all(m: Map(int, int), mp: Map((int, int), int)) -> (Map(int, int), Map(int, int), Map((int, int), int)) = (
    m.rekey(inc),
    m.rekey(neg),
    mp.rekey(swap),
);
"#;
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
    assert!(p.errors.is_empty(), "parse: {:?}", p.errors);
    assert!(r.errors.is_empty(), "resolve: {:?}", r.errors);
    assert!(
        !t.has_errors(),
        "unexpected errors: {:?}",
        t.diags.as_slice()
    );

    let annots = collect_injective_annots(&p.arena, &p.top_decls, &r, &interner);
    assert_eq!(annots.len(), 8);
    for info in annots.values() {
        assert_eq!(
            info.grade,
            FacetProofGrade::Proved,
            "expected Proved: {info:?}"
        );
    }

    let rep = parse_and_check_obligations(src, CheckBuildPolicy::TOTAL)?;
    assert!(
        rep.is_ok(),
        "unexpected obligation errors: {:?}",
        rep.diagnostics
    );
    let inj_obs: Vec<_> = rep
        .obligations
        .iter()
        .filter(|o| {
            matches!(
                o.kind,
                SurfaceObligationKind::AlgebraicClaim(
                    AlgebraicClaimKind::Injective | AlgebraicClaimKind::Bijective
                )
            )
        })
        .collect();
    assert_eq!(inj_obs.len(), 8);
    for ob in inj_obs {
        assert!(ob.grade.is_proof_grade(), "expected proof grade: {ob:?}");
    }
    Ok(())
}

#[test]
fn claim1_bare_unique_refused_vs_transactional_unique_runtime_collision() -> TestRes {
    let bare_src = r#"
@unique(id)
struct User { id: int, name: Utf8String }
bad(users: Set(User)) -> Map(int, User) = users.rekey(u -> u.id);
"#;
    let mut interner = Interner::new();
    let (_, _, t_bare) = check_module_source(FileId(0), bare_src, &mut interner);
    assert!(
        t_bare
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_REMAP_UNPROVED_INJECTIVE),
        "bare @unique must emit E_REMAP_UNPROVED_INJECTIVE: {:?}",
        t_bare.diags.as_slice()
    );

    let tx_src = r#"
@unique(id, #transactional)
struct User { id: int, name: Utf8String }

rekey_tx(users: Set(User)) -> Map(int, User) | #collision = users.rekey(u -> u.id);

main() -> Map(int, User) | #collision = {
    local u1 = User(id: 7, name: "alice");
    local u2 = User(id: 7, name: "bob");
    rekey_tx(Set(u1, u2))
};
"#;
    let (p, r, t, elab) = elaborate_module_source(FileId(0), tx_src, &mut interner)?;
    assert!(p.errors.is_empty());
    assert!(r.errors.is_empty());
    assert!(
        !t.has_errors(),
        "unexpected errors: {:?}",
        t.diags.as_slice()
    );
    let mut tx_plans = 0usize;
    for (raw_eid, _) in t.expr_types.iter() {
        if let Some(pl) = t.remap_plan(ExprId(raw_eid)) {
            tx_plans += 1;
            assert!(
                pl.may_collide,
                "transactional @unique plan must preserve may_collide"
            );
        }
    }
    assert_eq!(tx_plans, 1);
    let got = elab
        .kernel
        .eval_entry(&mut interner)?
        .ok_or("missing main")?;
    let col_sym = interner.intern("collision");
    assert_eq!(
        got,
        Value::atom(col_sym),
        "colliding transactional @unique rekey must return #collision, got {got:?}"
    );
    // Non-colliding input succeeds with a nested user map.
    let rekey_sym = interner.intern("rekey_tx");
    let id_sym = interner.intern("id");
    let name_sym = interner.intern("name");
    let mut rec = BTreeMap::new();
    rec.insert(id_sym, Value::Int(Int::from(7)));
    rec.insert(name_sym, Value::Str("alice".to_string()));
    let u1 = Value::Record(rec);
    let set_one = Value::Family(BTreeMap::from([(u1.clone(), u1.clone())]));
    let ok_val = elab
        .kernel
        .eval_call(rekey_sym, &[set_one], &mut interner)?;
    assert_eq!(
        ok_val,
        Value::Family(BTreeMap::from([(Value::Int(Int::from(7)), u1)]))
    );
    Ok(())
}
