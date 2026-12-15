//! Adversarial soundness regression tests for pre-`v0.0.1` `zed-check` audit:
//! 1. Extended float literal DoS on long fractional decimal strings (`numeric_family.rs`).
//! 2. Transitive `@cryptosafe` callee under `@memoized` (`effects/memoized.rs`).
//! 3. `@cost(O(1))` soundness across `ParBool`, `Annotated`, `WithFacet`, `Without`, `Remap`, and
//!    local decls (`cost_check/{scc,derive}.rs`).
//! 4. `check_jvp_units` preserving derived tangent unit for dimensionless output in
//!    `DirectionalScale` mode (`ad/units.rs`).

use std::time::Instant;

use zed_check::cost_check::{CostCheckConfig, E_COST_CLAIM_EXCEEDED, check_unit_cost_plan};
use zed_check::effects::E_MEMOIZED_CRYPTOSAFE;
use zed_check::numeric_family::parse_extended_float_lexeme;
use zed_check::unit_check::{QuantityType, UnitCheckEnv, UnitOrigin};
use zed_check::{
    JvpUnitMode, check_jvp_units, check_module_source, standard_prelude_with_collections,
};
use zed_domains::units::Unit;
use zed_domains::units_affine::NumericKind;
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::{FileId, Span};
use zed_syntax::parse_module;

#[test]
fn bug1_extended_float_long_fractional_no_dos_and_exact_rne() {
    let mut long_lit = String::from("0.");
    for _ in 0..80_000 {
        long_lit.push('1');
    }
    long_lit.push_str("f8e4m3fn");

    let t0 = Instant::now();
    let parsed = parse_extended_float_lexeme(&long_lit, false);
    let elapsed = t0.elapsed();
    assert!(parsed.is_some(), "expected valid extended float parse");
    assert!(
        elapsed.as_millis() < 200,
        "extended float literal parse took {}ms (DoS regression)",
        elapsed.as_millis()
    );

    // Exact midpoint + sticky digit check for f4e2m1:
    // In f4e2m1, 1.0 and 1.5 are adjacent; midpoint is 1.25.
    // 1.25 rounds to even (1.0), while 1.25000...0001 MUST round up to 1.5.
    let mut just_above_mid = String::from("1.25");
    for _ in 0..2_000 {
        just_above_mid.push('0');
    }
    just_above_mid.push_str("1f4e2m1");
    let (v_exact_mid, _) = parse_extended_float_lexeme("1.25f4e2m1", false).unwrap();
    let (v_above_mid, _) = parse_extended_float_lexeme(&just_above_mid, false).unwrap();
    let (v_neg_above_mid, _) = parse_extended_float_lexeme(&just_above_mid, true).unwrap();
    assert_eq!(v_exact_mid, 1.0);
    assert_eq!(v_above_mid, 1.5);
    assert_eq!(v_neg_above_mid, -1.5);
}

#[test]
fn bug2_memoized_transitive_cryptosafe_callee_rejected() {
    // 1. Direct callee is @cryptosafe.
    let src = r#"
@cryptosafe
secret_step(x: i64) -> i64 = x;

@memoized
leaky_cache(x: i64) -> i64 = secret_step(x);
"#;
    let mut interner = Interner::new();
    let (parsed, _, typed) = check_module_source(FileId(101), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    assert!(
        typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_MEMOIZED_CRYPTOSAFE),
        "expected E_MEMOIZED_CRYPTOSAFE for transitive @cryptosafe callee, got {:?}",
        typed.diags
    );

    // 2. Multi-hop transitive @cryptosafe (leaky2 -> middle -> leaf_secret).
    let multi_hop = r#"
@cryptosafe
leaf_secret(x: i64) -> i64 = x;

middle(x: i64) -> i64 = leaf_secret(x);

@memoized
leaky2(x: i64) -> i64 = middle(x);
"#;
    let mut interner_mh = Interner::new();
    let (pmh, _, tmh) = check_module_source(FileId(1011), multi_hop, &mut interner_mh);
    assert!(pmh.errors.is_empty(), "{:?}", pmh.errors);
    assert!(
        tmh.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_MEMOIZED_CRYPTOSAFE),
        "expected E_MEMOIZED_CRYPTOSAFE for multi-hop @cryptosafe callee, got {:?}",
        tmh.diags
    );

    // 3. Negative control: pure non-cryptosafe helper called by @memoized must still pass.
    let ok_src = r#"
pure_step(x: i64) -> i64 = x;

@memoized
ok_cache(x: i64) -> i64 = pure_step(x);
"#;
    let mut interner2 = Interner::new();
    let (p2, _, t2) = check_module_source(FileId(102), ok_src, &mut interner2);
    assert!(p2.errors.is_empty() && !t2.has_errors(), "{:?}", t2.diags);
}

fn run_cost_check(src: &str) -> Vec<String> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(103), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let report = check_unit_cost_plan(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &interner,
        CostCheckConfig::default(),
    );
    report
        .refusals
        .into_iter()
        .map(|d| d.code().to_owned())
        .collect()
}

#[test]
fn bug3_cost_check_rejects_o1_claim_on_par_bool_annotated_and_without_loops() {
    // 1. O(n) loop hidden inside `&&&` (Expr::ParBool)
    let par_loop = r#"
@cost(O(1))
bad_par_loop(n: int) -> bool = true &&& (loop {
    initial i = 0;
    while i < n;
    i' = i + 1;
}.i > 0);
"#;
    let codes1 = run_cost_check(par_loop);
    assert!(
        codes1.iter().any(|c| c == E_COST_CLAIM_EXCEEDED),
        "expected E_COST_CLAIM_EXCEEDED for O(n) loop inside &&&, got {codes1:?}"
    );

    // 2. Recursion hidden inside `&&&` (Expr::ParBool)
    let par_rec = r#"
@cost(O(1))
bad_par_rec(n: int) -> bool = if n <= 0 { true } else { (n > 0) &&& bad_par_rec(n - 1) };
"#;
    let codes2 = run_cost_check(par_rec);
    assert!(
        codes2.iter().any(|c| c == E_COST_CLAIM_EXCEEDED),
        "expected E_COST_CLAIM_EXCEEDED for recursion inside &&&, got {codes2:?}"
    );

    // 3. O(n) loop hidden inside `@inline` (Expr::Annotated)
    let annot_loop = r#"
@cost(O(1))
bad_annot(n: int) -> int = @inline (loop {
    initial i = 0;
    while i < n;
    i' = i + 1;
}.i);
"#;
    let codes3 = run_cost_check(annot_loop);
    assert!(
        codes3.iter().any(|c| c == E_COST_CLAIM_EXCEEDED),
        "expected E_COST_CLAIM_EXCEEDED for O(n) loop inside @inline, got {codes3:?}"
    );

    // 4. O(n) loop hidden inside `without` (Expr::Without)
    let without_loop = r#"
@cost(O(1))
bad_without(n: int) -> int = (loop {
    initial i = 0;
    while i < n;
    i' = i + 1;
}.i) without taint;
"#;
    let codes4 = run_cost_check(without_loop);
    assert!(
        codes4.iter().any(|c| c == E_COST_CLAIM_EXCEEDED),
        "expected E_COST_CLAIM_EXCEEDED for O(n) loop inside without, got {codes4:?}"
    );

    // 5. O(n) loop hidden inside `with` facet (Expr::WithFacet)
    let with_facet_loop = r#"
@cost(O(1))
bad_with_facet(n: int) -> int = (loop {
    initial i = 0;
    while i < n;
    i' = i + 1;
}.i) with bound(10);
"#;
    let codes5 = run_cost_check(with_facet_loop);
    assert!(
        codes5.iter().any(|c| c == E_COST_CLAIM_EXCEEDED),
        "expected E_COST_CLAIM_EXCEEDED for O(n) loop inside with facet, got {codes5:?}"
    );

    // 5b. O(n) loop hidden inside `without units(...)` with args (Expr::Without args)
    let without_args_loop = r#"
@cost(O(1))
bad_without_args(n: int) -> int = (loop {
    initial i = 0;
    while i < n;
    i' = i + 1;
}.i) without units("m");
"#;
    let codes5b = run_cost_check(without_args_loop);
    assert!(
        codes5b.iter().any(|c| c == E_COST_CLAIM_EXCEEDED),
        "expected E_COST_CLAIM_EXCEEDED for O(n) loop inside without(args), got {codes5b:?}"
    );

    // 5c. Remap expression under @cost(O(1)) must fail closed (Expr::Remap -> unbounded)
    let remap_o1 = r#"
@cost(O(1))
bad_remap(m: Map(int, Map(int, int))) -> Map(int, int) = m as r -> c -> v into r -> v >< (+);
"#;
    let codes5c = run_cost_check(remap_o1);
    assert!(
        codes5c.iter().any(|c| c == E_COST_CLAIM_EXCEEDED),
        "expected E_COST_CLAIM_EXCEEDED for remap under @cost(O(1)), got {codes5c:?}"
    );

    // 6. Negative control: genuine O(1) expression inside `&&&` must pass.
    let ok_par = r#"
@cost(O(1))
good_par(a: bool, b: bool) -> bool = a &&& b;
"#;
    let codes_ok = run_cost_check(ok_par);
    assert!(
        codes_ok.is_empty(),
        "expected genuine O(1) &&& to pass, got {codes_ok:?}"
    );
}

#[test]
fn bug4_jvp_directional_scale_preserves_derived_unit_for_dimensionless_output() {
    let mut interner = Interner::new();
    let env = UnitCheckEnv::with_prelude(&mut interner).expect("si prelude");
    let m_unit = Unit::axis(env.prelude_ids().meter, None);
    let s_unit = Unit::axis(env.prelude_ids().second, None);
    let m_per_s = Unit::linear(m_unit.vec.div(&s_unit.vec), None);
    let inv_s = Unit::linear(Unit::one().vec.div(&s_unit.vec), None);

    let x_qty = QuantityType::strict(NumericKind::F64, m_unit.clone(), UnitOrigin::Derived);
    let dx_qty = QuantityType::strict(NumericKind::F64, m_per_s, UnitOrigin::Derived);

    // 1. f: m -> 1 (dimensionless output, return_unit = None), dx: m/s => df/dt has unit 1/s.
    let out = check_jvp_units(
        &env,
        &interner,
        JvpUnitMode::DirectionalScale,
        &[Some(x_qty.clone())],
        &[Some(dx_qty)],
        None,
        Span::synthetic(),
    )
    .expect("directional jvp with dimensionless output should succeed");
    let dy = out.expect("expected derived tangent unit 1/s, got None");
    assert_eq!(dy.effective_unit(), inv_s);

    // 2. Negative control: f: m -> 1, dx: m => derived_dy is dimensionless (1), returns None.
    let out_dimless = check_jvp_units(
        &env,
        &interner,
        JvpUnitMode::DirectionalScale,
        &[Some(x_qty.clone())],
        &[Some(x_qty)],
        None,
        Span::synthetic(),
    )
    .expect("dimensionless derived tangent should succeed");
    assert!(
        out_dimless.is_none(),
        "expected None when derived_dy is dimensionless unkinded, got {out_dimless:?}"
    );

    // 3. Fallback numeric kind from tangent_units when primal_units has None.
    let dx_f32_s = QuantityType::strict(NumericKind::F32, s_unit.clone(), UnitOrigin::Derived);
    let out_f32 = check_jvp_units(
        &env,
        &interner,
        JvpUnitMode::DirectionalScale,
        &[None],
        &[Some(dx_f32_s)],
        None,
        Span::synthetic(),
    )
    .expect("tangent-only unit should succeed");
    let dy_f32 = out_f32.expect("expected derived tangent unit s");
    assert_eq!(dy_f32.numeric, NumericKind::F32);
    assert_eq!(dy_f32.effective_unit(), s_unit);
}
