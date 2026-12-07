//! Targeted regression suite covering IEEE finite-range overflow bounds,
//! fixed-point input quantization error, `Fma` accumulator width, carrier-aware
//! `@approx` budget evaluation, fail-closed AD `jvp` kink detection, and
//! spec-conformant `matmul` contraction (`design/04-05 §§4, 6, 8.4, 9.3`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::approx::{ApproxConfig, check_unit_approx_with_config};
use zed_check::error_bounds::{
    ApproxPrefer, ApproxSpec, BoundInterval, E_APPROX_BUDGET_EXCEEDED, ErrorBoundRefusal,
    FixedContainer, LoweredNode, LoweredNumericDag, LoweredOp, NumericCarrier, check_lowered_dag,
    plan_fixed_auto, verify_fixed_carrier,
};
use zed_check::linalg::contraction::check_spec_matmul;
use zed_check::linalg::{StructuredMatrixKind as S, check_ast_linalg};
use zed_check::tensor::{
    ShapeAxis, ShapeUnifier, SizeExpr, TensorCarrier as Tc, TensorShape, TensorType,
};
use zed_check::unit_check::UnitCheckEnv;
use zed_check::{
    CheckConfig, check_module_source_with_config, check_unit, check_unit_jvp_calls,
    standard_prelude_with_collections,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_resolve::resolve_unit;
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_types::TypeNode;

type TestRes = Result<(), Box<dyn Error>>;

fn rat(n: i64, d: i64) -> Result<Rat, Box<dyn Error>> {
    Ok(Rat::new(Int::from(n), Int::from(d))?)
}

fn iv(ln: i64, ld: i64, hn: i64, hd: i64) -> Result<BoundInterval, Box<dyn Error>> {
    BoundInterval::new(rat(ln, ld)?, rat(hn, hd)?).ok_or_else(|| "invalid interval".into())
}

fn lnode(op: LoweredOp, carrier: NumericCarrier) -> LoweredNode {
    LoweredNode { op, carrier }
}

fn linp(index: u32, name: &str, domain: BoundInterval, carrier: NumericCarrier) -> LoweredNode {
    lnode(
        LoweredOp::Input {
            index,
            name: name.to_owned(),
            domain,
        },
        carrier,
    )
}

fn ldag(name: &str, nodes: Vec<LoweredNode>) -> LoweredNumericDag {
    LoweredNumericDag {
        name: name.to_owned(),
        span: Span::synthetic(),
        nodes,
    }
}

fn mk_shape(dims: &[usize]) -> TensorShape {
    TensorShape {
        axes: dims
            .iter()
            .map(|&d| ShapeAxis::unnamed(SizeExpr::from_usize(d)))
            .collect(),
    }
}

fn mk_tensor(dims: &[usize]) -> TensorType {
    TensorType::plain(Tc::F64, mk_shape(dims))
}

fn check_f32_and_f16_overflow(loose_spec: &ApproxSpec) -> TestRes {
    let exp_ovf = ldag(
        "exp_ovf",
        vec![
            linp(0, "x", iv(0, 1, 100, 1)?, NumericCarrier::F32),
            lnode(LoweredOp::Exp(0), NumericCarrier::F32),
        ],
    );
    assert!(matches!(
        check_lowered_dag(exp_ovf, NumericCarrier::F32, loose_spec.clone()),
        Err(ErrorBoundRefusal::Singularity { op: "overflow", .. })
    ));
    let exp_ok = ldag(
        "exp_ok",
        vec![
            linp(0, "x", iv(87, 1, 88, 1)?, NumericCarrier::F32),
            lnode(LoweredOp::Exp(0), NumericCarrier::F32),
        ],
    );
    assert!(check_lowered_dag(exp_ok, NumericCarrier::F32, loose_spec.clone()).is_ok());

    let f16_ovf = ldag(
        "f16_ovf",
        vec![
            linp(0, "x", iv(100, 1, 300, 1)?, NumericCarrier::F16),
            lnode(LoweredOp::Mul(0, 0), NumericCarrier::F16),
        ],
    );
    assert!(matches!(
        check_lowered_dag(f16_ovf, NumericCarrier::F16, loose_spec.clone()),
        Err(ErrorBoundRefusal::Singularity { op: "overflow", .. })
    ));
    let f16_ok = ldag(
        "f16_ok",
        vec![
            linp(0, "x", iv(100, 1, 255, 1)?, NumericCarrier::F16),
            lnode(LoweredOp::Mul(0, 0), NumericCarrier::F16),
        ],
    );
    assert!(check_lowered_dag(f16_ok, NumericCarrier::F16, loose_spec.clone()).is_ok());
    Ok(())
}

#[test]
fn ieee_finite_range_overflow_rejected_for_f16_bf16_f32_and_f64() -> TestRes {
    let loose_spec = ApproxSpec {
        abs_err: None,
        rel_err: Some(rat(1, 2)?),
        prefer: ApproxPrefer::Default,
        strategy: None,
        span: Span::synthetic(),
    };
    check_f32_and_f16_overflow(&loose_spec)?;

    let bf16_ovf = ldag(
        "bf16_ovf",
        vec![
            linp(0, "x", iv(0, 1, 100, 1)?, NumericCarrier::Bf16),
            lnode(LoweredOp::Exp(0), NumericCarrier::Bf16),
        ],
    );
    assert!(matches!(
        check_lowered_dag(bf16_ovf, NumericCarrier::Bf16, loose_spec.clone()),
        Err(ErrorBoundRefusal::Singularity { op: "overflow", .. })
    ));
    let huge_f64 = BoundInterval::new(Rat::from_int(Int::pow2(600)), Rat::from_int(Int::pow2(600)))
        .ok_or("invalid f64 interval")?;
    let f64_ovf = ldag(
        "f64_ovf",
        vec![
            linp(0, "x", huge_f64, NumericCarrier::F64),
            lnode(LoweredOp::Mul(0, 0), NumericCarrier::F64),
        ],
    );
    assert!(matches!(
        check_lowered_dag(f64_ovf, NumericCarrier::F64, loose_spec),
        Err(ErrorBoundRefusal::Singularity { op: "overflow", .. })
    ));

    assert!(NumericCarrier::Exact.max_finite().is_none());
    assert!(
        NumericCarrier::Fixed {
            int_bits: 8,
            frac_bits: 8,
            signed: true
        }
        .max_finite()
        .is_none()
    );
    assert!(NumericCarrier::F16.max_finite().is_some());
    assert!(NumericCarrier::Bf16.max_finite().is_some());
    assert!(NumericCarrier::F32.max_finite().is_some());
    assert!(NumericCarrier::F64.max_finite().is_some());
    Ok(())
}

fn check_fixed_input_quantization() -> TestRes {
    let sq_dag = ldag(
        "sq",
        vec![
            linp(0, "x", iv(0, 1, 1, 1)?, NumericCarrier::F32),
            lnode(LoweredOp::Mul(0, 0), NumericCarrier::F32),
        ],
    );
    let plan = plan_fixed_auto(&sq_dag, &rat(1, 8)?, true).map_err(|e| format!("{e:?}"))?;
    assert!(
        plan.frac_bits >= 3,
        "input quantization requires frac_bits >= 3, got {}",
        plan.frac_bits
    );
    assert!(matches!(
        verify_fixed_carrier(&sq_dag, 2, 2, true, &rat(1, 8)?),
        Err(ErrorBoundRefusal::BudgetExceeded { .. })
    ));
    let f22 = NumericCarrier::Fixed {
        int_bits: 2,
        frac_bits: 2,
        signed: true,
    };
    let explicit_fixed = ldag(
        "explicit_sq",
        vec![
            linp(0, "x", iv(0, 1, 1, 1)?, NumericCarrier::F32),
            lnode(LoweredOp::Mul(0, 0), f22),
        ],
    );
    assert!(matches!(
        check_lowered_dag(
            explicit_fixed,
            f22,
            ApproxSpec {
                abs_err: Some(rat(1, 8)?),
                rel_err: None,
                prefer: ApproxPrefer::Default,
                strategy: None,
                span: Span::synthetic(),
            },
        ),
        Err(ErrorBoundRefusal::BudgetExceeded { .. })
    ));
    Ok(())
}

#[test]
fn fixed_auto_charges_input_quantization_and_fma_widens_accumulator() -> TestRes {
    check_fixed_input_quantization()?;
    // Non-vacuous C3 test: a,b in [-1/2, 1/2], c in [-4000, 4000] on Fixed(13, 10) signed.
    // Without C3, req_ms[a]+req_ms[b]+2*10 = 1+1+20 = 22 <= 32 -> I32;
    // with C3, max(2, 13, 13) + 1 + 20 = 34 > 32 -> must widen accumulator to I64!
    let fma_dag = ldag(
        "fma_widen",
        vec![
            linp(0, "a", iv(-1, 2, 1, 2)?, NumericCarrier::F64),
            linp(1, "b", iv(-1, 2, 1, 2)?, NumericCarrier::F64),
            linp(2, "c", iv(-4000, 1, 4000, 1)?, NumericCarrier::F64),
            lnode(LoweredOp::Fma(0, 1, 2), NumericCarrier::F64),
        ],
    );
    let fma_plan = verify_fixed_carrier(&fma_dag, 13, 10, true, &rat(100, 1)?)
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!(fma_plan.value_container, FixedContainer::I32);
    assert_eq!(
        fma_plan.accumulator_container,
        FixedContainer::I64,
        "Fma aligned sum (max(2,13,13)+1+20 = 34 bits) must widen accumulator to I64"
    );
    let ops_dag = ldag(
        "all_ops",
        vec![
            linp(0, "x", iv(1, 1, 1, 1)?, NumericCarrier::F64),
            lnode(LoweredOp::Neg(0), NumericCarrier::F64),
            lnode(LoweredOp::Abs(1), NumericCarrier::F64),
            lnode(LoweredOp::Add(0, 2), NumericCarrier::F64),
            lnode(LoweredOp::Sub(3, 0), NumericCarrier::F64),
            lnode(LoweredOp::Div(4, 0), NumericCarrier::F64),
            lnode(LoweredOp::Sqrt(5), NumericCarrier::F64),
            lnode(LoweredOp::Exp(6), NumericCarrier::F64),
            lnode(LoweredOp::Log(7), NumericCarrier::F64),
            lnode(LoweredOp::Sin(8), NumericCarrier::F64),
            lnode(LoweredOp::Cos(9), NumericCarrier::F64),
        ],
    );
    assert!(plan_fixed_auto(&ops_dag, &rat(1, 2)?, true).is_ok());
    Ok(())
}

#[test]
fn approx_budget_respects_f16_carrier_rounding() -> TestRes {
    // f16 unit roundoff is u = 2^-11 = 4.8828e-4.
    // On f16[3.0..=3.0], `x * 0.1` has non-exact const 0.1 + mul rounding >= 2*u ~ 9.77e-4,
    // which exceeds relErr 4.9e-4 (accepted previously when Exact carrier was hardcoded!)
    // while passing relErr 2e-3.
    let src = r#"
tight_f16(x: f16[3.0..=3.0]) -> f16 = @approx(relErr: 4.9e-4) (x * 0.1);
loose_f16(x: f16[3.0..=3.0]) -> f16 = @approx(relErr: 2e-3) (x * 0.1);
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    let rep = check_unit_approx_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
        ApproxConfig {
            verify_budgets: true,
            check_secret_flows: false,
        },
    );
    let tight = rep
        .sites
        .iter()
        .find(|s| s.owner == "tight_f16")
        .ok_or("missing tight_f16 site")?;
    let loose = rep
        .sites
        .iter()
        .find(|s| s.owner == "loose_f16")
        .ok_or("missing loose_f16 site")?;
    assert!(
        !tight.accepted,
        "tight f16 relErr 4.9e-4 must be rejected under f16 carrier rounding"
    );
    assert!(
        rep.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_APPROX_BUDGET_EXCEEDED),
        "expected {E_APPROX_BUDGET_EXCEEDED}, got {:?}",
        rep.diags.as_slice()
    );
    assert!(
        loose.accepted,
        "loose f16 relErr 2e-3 must pass under f16 carrier"
    );
    Ok(())
}

const JVP_SURFACE_SRC: &str = r#"
sin: f64 -> f64;
cos: f64 -> f64;
exp: f64 -> f64;
floor: f64 -> f64;
clamp: (f64, f64, f64) -> f64;
smooth_sin(x: f64) -> f64 = sin(x) + cos(x) + exp(x);
kink_floor(x: f64) -> f64 = floor(x);
kink_if(x: f64) -> f64 = if x > 0.0 { x } else { -x };
kink_match(x: f64) -> f64 = match x { 0.0 -> 0.0, _ -> x };
kink_clamp(x: f64) -> f64 = clamp(x, 0.0, 1.0);
driver(x: f64, g: f64 -> f64) -> () = {
    local _s0 = jvp(smooth_sin, x, 1.0);
    local _s1 = jvp((u: f64) -> sin(u), x, 1.0);
    local _k0 = jvp(kink_floor, x, 1.0);
    local _k1 = jvp((u: f64) -> floor(u), x, 1.0);
    local _k2 = jvp(kink_if, x, 1.0);
    local _k3 = jvp((u: f64) -> if u > 0.0 { u } else { -u }, x, 1.0);
    local _k4 = jvp(kink_match, x, 1.0);
    local _k5 = jvp(kink_clamp, x, 1.0);
    local _k6 = jvp(g, x, 1.0);
    ()
};
"#;

#[test]
fn ad_jvp_surface_detects_branch_kinks_discontinuous_builtins_and_opaque_callees() -> TestRes {
    let mut interner = Interner::new();
    let nd = interner.intern("notDifferentiable");
    let parsed = parse_module(FileId(1), JVP_SURFACE_SRC, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let mut prelude = standard_prelude_with_collections(&mut interner);
    for extra in ["jvp", "sin", "cos", "exp", "floor", "clamp"] {
        prelude.funcs.push(interner.intern(extra));
    }
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(JVP_SURFACE_SRC),
    );
    let report = check_unit_jvp_calls(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut typed,
        &interner,
        Some(nd),
    );
    assert!(
        report.diagnostics.is_empty(),
        "unexpected JVP diags: {:?}",
        report.diagnostics
    );
    assert_eq!(report.checked_calls.len(), 9);
    let kinky_count = report
        .checked_calls
        .iter()
        .filter(|c| c.typed.may_produce_not_diff)
        .count();
    let smooth_count = report.checked_calls.len() - kinky_count;
    assert_eq!((smooth_count, kinky_count), (2, 7));
    for site in report
        .checked_calls
        .iter()
        .filter(|c| c.typed.may_produce_not_diff)
    {
        assert!(matches!(
            typed.arena.get(site.typed.tangent_ret_ty),
            Some(TypeNode::Union(arms))
                if arms.iter().any(|&a| matches!(typed.arena.get(a), Some(TypeNode::Atom(s)) if *s == nd))
        ));
    }
    Ok(())
}

fn assert_spec_matmul_shape(
    uf: &mut ShapeUnifier,
    env: &UnitCheckEnv,
    int: &Interner,
    lhs: &[usize],
    rhs: &[usize],
    want: &[usize],
) -> TestRes {
    let out = check_spec_matmul(
        uf,
        env,
        &mk_tensor(lhs),
        &mk_tensor(rhs),
        S::Dense,
        S::Dense,
        int,
        Span::synthetic(),
    )
    .map_err(|d| d.headline)?;
    assert_eq!(out.tensor.shape, mk_shape(want));
    Ok(())
}

#[test]
fn spec_matmul_contracts_last_axis_of_lhs_with_first_axis_of_rhs() -> TestRes {
    let mut int = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut int)?;
    let mut uf = ShapeUnifier::new();
    assert_spec_matmul_shape(&mut uf, &env, &int, &[2, 3, 4], &[4, 5, 6], &[2, 3, 5, 6])?;
    assert_spec_matmul_shape(&mut uf, &env, &int, &[4, 3, 4], &[4, 4, 5], &[4, 3, 4, 5])?;
    assert_spec_matmul_shape(&mut uf, &env, &int, &[3], &[3, 5], &[5])?;

    let src = r#"
ok_contract(a: [f64; 2, 3, 4], b: [f64; 4, 5, 6], v: [f64; 3], m: [f64; 3, 5]) -> f64 = {
    local _p = matmul(a, b);
    local _q = matmul(v, m);
    0.0
};
bad_contract(a: [f64; 2, 3, 4], b: [f64; 2, 4, 5]) -> f64 = {
    local _bad = matmul(a, b);
    0.0
};
"#;
    let parsed = parse_module(FileId(2), src, &mut int);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let rep = check_ast_linalg(&mut env, &parsed.arena, &parsed.top_decls, &mut int);
    assert_eq!(rep.diagnostics.len(), 1, "{:?}", rep.diagnostics);
    assert!(
        rep.expr_types
            .values()
            .any(|t| t.tensor.shape == mk_shape(&[2, 3, 5, 6]))
    );
    assert!(
        rep.expr_types
            .values()
            .any(|t| t.tensor.shape == mk_shape(&[5]))
    );
    Ok(())
}
