//! Frontend integration tests for `@approx(...)` budget validation,
//! `zed-domains` interval lowering, symbolic Taylor checking, and
//! `@approx(absErr: e, prefer: #fixed)` auto-integerization (`zed-check::error_bounds`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::check_module_source;
use zed_check::error_bounds::{
    ApproxPrefer, ApproxSpec, BoundInterval, E_APPROX_BUDGET_EXCEEDED, E_APPROX_INVALID_BUDGET,
    E_APPROX_SINGULARITY, E_APPROX_UNBOUNDED_INPUT, E_FIXED_OVERFLOW, ErrorBoundRefusal,
    ErrorBoundReport, FixedContainer, LoweredNode, LoweredNumericDag, LoweredOp, NumericCarrier,
    check_lowered_dag, check_unit_approx_bounds, is_exact_const_in_carrier, plan_fixed_auto,
    refusal_to_diag, validate_approx_budget, verify_fixed_carrier,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::{FileId, Span};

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

fn check_approx(src: &str) -> ErrorBoundReport {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    check_unit_approx_bounds(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )
}

#[test]
fn rule1_budget_validation_and_carrier_properties() -> TestRes {
    assert_eq!(NumericCarrier::Exact.label(), "exact");
    assert_eq!(NumericCarrier::F16.label(), "f16");
    assert_eq!(NumericCarrier::Bf16.label(), "bf16");
    assert_eq!(NumericCarrier::F32.label(), "f32");
    assert_eq!(NumericCarrier::F64.label(), "f64");
    assert_eq!(
        NumericCarrier::Fixed {
            int_bits: 2,
            frac_bits: 14,
            signed: true
        }
        .label(),
        "Fixed"
    );
    assert_eq!(
        NumericCarrier::Fixed {
            int_bits: 8,
            frac_bits: 8,
            signed: false
        }
        .label(),
        "UFixed"
    );
    assert_eq!(FixedContainer::I16.bits(), 16);
    assert_eq!(FixedContainer::I32.bits(), 32);
    assert_eq!(FixedContainer::I64.bits(), 64);
    assert_eq!(FixedContainer::I128.bits(), 128);
    assert!(BoundInterval::new(Rat::one(), Rat::zero()).is_none());

    let sp = Span::synthetic();
    // Missing budget.
    let empty_spec = ApproxSpec {
        abs_err: None,
        rel_err: None,
        prefer: ApproxPrefer::Default,
        strategy: None,
        span: sp,
    };
    assert!(matches!(
        validate_approx_budget(NumericCarrier::F64, &empty_spec),
        Err(ErrorBoundRefusal::InvalidBudget { .. })
    ));
    // Non-positive absErr.
    let neg_abs = ApproxSpec {
        abs_err: Some(Rat::zero()),
        rel_err: None,
        prefer: ApproxPrefer::Default,
        strategy: None,
        span: sp,
    };
    assert!(matches!(
        validate_approx_budget(NumericCarrier::F64, &neg_abs),
        Err(ErrorBoundRefusal::InvalidBudget { .. })
    ));
    // Non-positive relErr.
    let neg_rel = ApproxSpec {
        abs_err: None,
        rel_err: Some(rat(-1, 10)?),
        prefer: ApproxPrefer::Default,
        strategy: None,
        span: sp,
    };
    assert!(matches!(
        validate_approx_budget(NumericCarrier::F64, &neg_rel),
        Err(ErrorBoundRefusal::InvalidBudget { .. })
    ));
    // Sub-ULP relErr for f64, f32, f16, bf16.
    for (carrier, sub_ulp) in [
        (NumericCarrier::F64, Rat::new(Int::one(), Int::pow2(54))?),
        (NumericCarrier::F32, Rat::new(Int::one(), Int::pow2(25))?),
        (NumericCarrier::F16, Rat::new(Int::one(), Int::pow2(12))?),
        (NumericCarrier::Bf16, Rat::new(Int::one(), Int::pow2(9))?),
    ] {
        let spec = ApproxSpec {
            abs_err: None,
            rel_err: Some(sub_ulp),
            prefer: ApproxPrefer::Default,
            strategy: None,
            span: sp,
        };
        assert!(matches!(
            validate_approx_budget(carrier, &spec),
            Err(ErrorBoundRefusal::InvalidBudget { .. })
        ));
    }
    // prefer: #fixed without absErr.
    let fixed_no_abs = ApproxSpec {
        abs_err: None,
        rel_err: Some(rat(1, 100)?),
        prefer: ApproxPrefer::Fixed,
        strategy: None,
        span: sp,
    };
    assert!(matches!(
        validate_approx_budget(NumericCarrier::F32, &fixed_no_abs),
        Err(ErrorBoundRefusal::InvalidBudget { .. })
    ));
    // Cover refusal_to_diag with empty witnesses on BudgetExceeded & FixedOverflow.
    let d_be = refusal_to_diag(&ErrorBoundRefusal::BudgetExceeded {
        span: sp,
        proved: Rat::one(),
        budget: rat(1, 10)?,
        witness: Vec::new(),
    });
    assert_eq!(d_be.code.as_str(), E_APPROX_BUDGET_EXCEEDED);
    let d_fo = refusal_to_diag(&ErrorBoundRefusal::FixedOverflow {
        span: sp,
        required_int_bits: 5,
        declared_int_bits: 3,
        witness: Vec::new(),
    });
    assert_eq!(d_fo.code.as_str(), E_FIXED_OVERFLOW);
    Ok(())
}

#[test]
fn surface_approx_horner_biquad_fixed_auto_and_refusals() -> TestRes {
    // 1. Valid @approx Horner polynomial + local bindings + unary neg + int-bounded input + strategy/fast.
    let ok_src = r#"
@approx(absErr: 1e-5, relErr: 1e-5, prefer: #fast, strategy: #horner)
horner32(x: f32[-0.5..=0.5]) -> f32 = {
    local t1 = (x + 0.5f32) * x;
    local t2 = (t1 - 0.25f32) * x;
    t2 + 1.0f32
};

@approx(absErr: 1e-10)
disc64(a: f64[1.0..=2.0], b: f64[5.0..=6.0], c: f64[0.5..=1.0]) -> f64 =
    b * b - 4.0 * a * c;

@approx(absErr: 1e-4, prefer: #fixed)
biquad_step(x: f32[-0.5..=0.5], y: f32[-0.5..=0.5]) -> f32 =
    0.5f32 * x + 0.25f32 * y;

@approx(absErr: 1/1000)
unused_tail(x: f64[1.0..=2.0], y: f64[3.0..=4.0]) -> f64 = {
    local kept = -x * 2.0 + 2.0;
    local dead = y * 5.0;
    kept
};

@approx(absErr: 1/100)
exact_int_fn(n: int[1..=10]) -> int = n + 3;

@approx(absErr: 1e-2)
narrow_f16(x: f16[0.25..=0.5]) -> f16 = x + 1.0f16;

@approx(absErr: 1e-1)
narrow_bf16(x: bf16[0.25..=0.5]) -> bf16 = x + 1.0bf16;

@checked
@approx(absErr: 0.001r)
rat_const_fn(x: f64[1.0..=2.0]) -> f64 = x + 0.5r;
"#;
    let rep = check_approx(ok_src);
    assert!(
        rep.refusals.is_empty(),
        "unexpected refusals: {:?}",
        rep.refusals
    );
    assert_eq!(rep.verified.len(), 8);
    let fixed_site = rep
        .verified
        .iter()
        .find(|s| s.dag.name == "biquad_step")
        .ok_or("missing biquad_step")?;
    let plan = fixed_site
        .fixed_plan
        .as_ref()
        .ok_or("expected synthesized fixed_plan")?;
    assert!(plan.proved_error <= rat(1, 10_000)?);
    assert!(plan.value_container <= FixedContainer::I32);

    // 2. Surface refusals: invalid budget, sub-ULP, unknown arg, bad prefer, unbounded, div0, budget exceeded.
    let bad_src = r#"
@approx(relErr: 1e-20)
sub_ulp(x: f64[1.0..=2.0]) -> f64 = x + 1.0;

@approx(absErr: 0.0)
zero_budget(x: f32[1.0..=2.0]) -> f32 = x + 1.0f32;

@approx(unknownKey: 1e-4)
bad_key(x: f32[1.0..=2.0]) -> f32 = x;

@approx(absErr: 1e-4, prefer: #bogus)
bad_prefer(x: f32[1.0..=2.0]) -> f32 = x;

@approx(absErr: 1e-4, prefer: 123)
non_atom_prefer(x: f32[1.0..=2.0]) -> f32 = x;

@approx(absErr: 1e-4)
unbounded_f(x: f32) -> f32 = x + 1.0f32;

@approx(absErr: 1e-4)
unbounded_i(x: int) -> int = x + 1;

@approx(absErr: 1e-4)
div_zero(x: f32[-1.0..=1.0]) -> f32 = 1.0f32 / x;

@approx(relErr: 1e-3)
rel_zero_out(x: f32[-1.0..=1.0]) -> f32 = x + 0.0f32;

@approx(absErr: 1e-12)
exceed_f32(x: f32[1.0..=2.0]) -> f32 = (x + 1.0f32) * (x + 2.0f32);

@approx(absErr: 1e-4)
bad_op(x: f32[1.0..=2.0]) -> f32 = x < 2.0f32;

@approx(absErr: "oops")
non_num_budget(x: f32[1.0..=2.0]) -> f32 = x;

@approx(absErr: 1)
bool_param(b: bool) -> f64 = 1.0;

@approx(absErr: 1/100)
unbounded_half(x: f32[1.0..]) -> f32 = x;

@approx(absErr: 1/100)
bad_unary(x: f32[1.0..=2.0]) -> f32 = !x;

@approx(absErr: 1/100)
bad_if(x: f32[1.0..=2.0]) -> f32 = if true { x } else { x };

@approx(absErr: 1/100)
empty_blk(x: f32[1.0..=2.0]) -> f32 = { local tmp = x; };

@approx(absErr: 1/100)
non_bind_blk(x: f32[1.0..=2.0]) -> f32 = { x + 1.0f32; x };

@approx(absErr: 1/100)
indirect_call(x: f32[1.0..=2.0]) -> f32 = (x + 1.0f32)(x);

@approx(absErr: 1/100)
free_ident(x: f32[1.0..=2.0]) -> f32 = x + unknown_var;

@approx(absErr: -0.001r)
neg_rat_budget(x: f64[1.0..=2.0]) -> f64 = x;

@approx(absErr: -0.5)
neg_flt_budget(x: f64[1.0..=2.0]) -> f64 = x;

@approx(relErr: "oops")
bad_rel_str(x: f64[1.0..=2.0]) -> f64 = x;

@approx(absErr: 0.001r, strategy: 123)
bad_strat(x: f64[1.0..=2.0]) -> f64 = x;

@approx(absErr:)
missing_val(x: f64[1.0..=2.0]) -> f64 = x;

@approx(absErr: 1/100)
missing_call_arg(x: f64[1.0..=2.0]) -> f64 = abs(x:);

@approx(absErr: 1/100)
type NonFnDecl = int;
"#;
    let bad = check_approx(bad_src);
    assert_eq!(bad.verified.len(), 0);
    assert_eq!(bad.refusals.len(), 26);
    assert_eq!(bad.diagnostics.len(), 26);
    let codes: Vec<&str> = bad.diagnostics.iter().map(|d| d.code.as_str()).collect();
    assert!(codes.contains(&E_APPROX_INVALID_BUDGET));
    assert!(codes.contains(&E_APPROX_UNBOUNDED_INPUT));
    assert!(codes.contains(&E_APPROX_SINGULARITY));
    assert!(codes.contains(&E_APPROX_BUDGET_EXCEEDED));
    Ok(())
}

#[test]
fn surface_elementary_calls_and_direct_dag_evaluation_and_fixed_overflow() -> TestRes {
    // Surface calls to built-in sqrt/exp/log/sin/cos/fma/abs (unshadowed).
    let elem_src = r#"
@approx(absErr: 1e-8)
elem_ok(x: f64[1.0..=2.0], y: f64[0.25..=0.5], z: f64[-0.5..=0.5]) -> f64 = {
    local res = sqrt(x) + exp(x) + log(x) + sin(y) + cos(y) + fma(x, y, 1.0) + abs(z) + (1.0 / x) - y;
    local dead = y * 2.0;
    res
};

@approx(absErr: 1e-5, relErr: 1e-5)
neg_rel(x: f64[1.0..=2.0]) -> f64 = -x - 1.0;

@approx(absErr: 1e-4)
sqrt_bad(x: f64[-1.0..=1.0]) -> f64 = sqrt(x);

@approx(absErr: 1e-4)
log_bad(x: f64[0.0..=1.0]) -> f64 = log(x);

@approx(absErr: 1e-4)
exp_bad(x: f64[0.0..=500.0]) -> f64 = exp(x);

@approx(absErr: 1e-4)
unknown_call(x: f64[1.0..=2.0]) -> f64 = fma(x, x);
"#;
    let rep = check_approx(elem_src);
    assert_eq!(rep.verified.len(), 2);
    assert_eq!(rep.verified[0].dag.name, "elem_ok");
    assert_eq!(rep.refusals.len(), 4);

    // Direct LoweredNumericDag tests: empty DAG, explicit Fixed carrier pass & overflow,
    // unsigned synthesis, infeasible synthesis, and all refusal_to_diag arms.
    let sp = Span::synthetic();
    let empty_dag = LoweredNumericDag {
        name: "empty".to_owned(),
        span: sp,
        nodes: Vec::new(),
    };
    let spec_abs = ApproxSpec {
        abs_err: Some(rat(1, 1_000)?),
        rel_err: None,
        prefer: ApproxPrefer::Default,
        strategy: None,
        span: sp,
    };
    assert!(matches!(
        check_lowered_dag(empty_dag, NumericCarrier::F64, spec_abs.clone()),
        Err(ErrorBoundRefusal::UnsupportedExpr { .. })
    ));

    // Build a simple DAG: x in [10, 20], 2*x + (-x) + abs(-x) + log(small) + log(big) + sin(wide).
    let mut dag = LoweredNumericDag {
        name: "fixed_test".to_owned(),
        span: sp,
        nodes: vec![
            LoweredNode {
                op: LoweredOp::Input {
                    index: 0,
                    name: "x".to_owned(),
                    domain: iv(1, 2, 3, 2)?,
                },
                carrier: NumericCarrier::F32,
            },
            LoweredNode {
                op: LoweredOp::Const(rat(1, 2)?),
                carrier: NumericCarrier::F32,
            },
            LoweredNode {
                op: LoweredOp::Fma(0, 1, 1),
                carrier: NumericCarrier::F32,
            },
        ],
    };
    let fx_carrier = NumericCarrier::Fixed {
        int_bits: 3,
        frac_bits: 13,
        signed: true,
    };
    let checked_fx = check_lowered_dag(dag.clone(), fx_carrier, spec_abs.clone())
        .map_err(|e| format!("{e:?}"))?;
    assert!(checked_fx.total_abs_error <= rat(1, 1_000)?);

    // Fixed carrier without absErr fails InvalidBudget.
    let rel_only = ApproxSpec {
        abs_err: None,
        rel_err: Some(rat(1, 100)?),
        prefer: ApproxPrefer::Default,
        strategy: None,
        span: sp,
    };
    assert!(matches!(
        check_lowered_dag(dag.clone(), fx_carrier, rel_only),
        Err(ErrorBoundRefusal::InvalidBudget { .. })
    ));

    // Explicit verify_fixed_carrier overflow (int_bits too small) and invalid total bits (>128).
    let ov = verify_fixed_carrier(&dag, 1, 15, true, &rat(1, 100)?);
    assert!(matches!(ov, Err(ErrorBoundRefusal::FixedOverflow { .. })));
    if let Err(ref r) = ov {
        let d = refusal_to_diag(r);
        assert_eq!(d.code.as_str(), E_FIXED_OVERFLOW);
    }
    assert!(matches!(
        verify_fixed_carrier(&dag, 100, 40, true, &rat(1, 100)?),
        Err(ErrorBoundRefusal::FixedOverflow { .. })
    ));

    // Unsigned plan_fixed_auto succeeds on positive domain; impossible 2^-90 budget fails FixedOverflow.
    let uplan = plan_fixed_auto(&dag, &rat(1, 1_000)?, false).map_err(|e| format!("{e:?}"))?;
    assert!(!uplan.signed);
    let impossible = plan_fixed_auto(&dag, &Rat::new(Int::one(), Int::pow2(90))?, true);
    assert!(matches!(
        impossible,
        Err(ErrorBoundRefusal::FixedOverflow {
            declared_int_bits: 0,
            ..
        })
    ));
    if let Err(ref r) = impossible {
        let d = refusal_to_diag(r);
        assert_eq!(d.code.as_str(), E_FIXED_OVERFLOW);
    }

    // Exercise wide-sin/cos, neg-only abs, pos-only abs, log < 3/4, log > 3/2, and relErr exceeded.
    let f32c = NumericCarrier::F32;
    dag.nodes = vec![
        linp(0, "a", iv(-4, 1, -3, 1)?, f32c),
        linp(1, "b", iv(1, 16, 1, 8)?, f32c),
        linp(2, "c", iv(8, 1, 16, 1)?, f32c),
        lnode(LoweredOp::Abs(0), f32c),
        lnode(LoweredOp::Abs(2), f32c),
        lnode(LoweredOp::Log(1), f32c),
        lnode(LoweredOp::Log(2), f32c),
        lnode(LoweredOp::Sin(2), f32c),
        lnode(LoweredOp::Cos(2), f32c),
        lnode(LoweredOp::Add(3, 4), f32c),
        lnode(LoweredOp::Add(5, 6), f32c),
        lnode(LoweredOp::Add(7, 8), f32c),
        lnode(LoweredOp::Add(9, 10), f32c),
        lnode(LoweredOp::Add(12, 11), f32c),
    ];
    let _ok_big = check_lowered_dag(
        dag.clone(),
        f32c,
        ApproxSpec {
            abs_err: Some(rat(1, 100)?),
            rel_err: Some(rat(1, 100)?),
            prefer: ApproxPrefer::Default,
            strategy: None,
            span: sp,
        },
    )
    .map_err(|e| format!("{e:?}"))?;
    let rel_fail = check_lowered_dag(
        dag,
        f32c,
        ApproxSpec {
            abs_err: None,
            rel_err: Some(Rat::new(Int::one(), Int::pow2(40))?),
            prefer: ApproxPrefer::Default,
            strategy: None,
            span: sp,
        },
    );
    assert!(matches!(
        rel_fail,
        Err(ErrorBoundRefusal::BudgetExceeded { .. })
    ));

    let small_dag = ldag(
        "small",
        vec![
            linp(0, "x", iv(-2, 1, -1, 1)?, f32c),
            lnode(LoweredOp::Const(rat(1, 2)?), f32c),
            lnode(LoweredOp::Mul(0, 1), f32c),
        ],
    );
    assert!(matches!(
        check_lowered_dag(
            small_dag.clone(),
            f32c,
            ApproxSpec {
                abs_err: None,
                rel_err: Some(rat(1, 10)?),
                prefer: ApproxPrefer::Fixed,
                strategy: None,
                span: sp
            }
        ),
        Err(ErrorBoundRefusal::InvalidBudget { .. })
    ));
    assert!(matches!(
        verify_fixed_carrier(&small_dag, 4, 4, true, &rat(1, 1_000_000)?),
        Err(ErrorBoundRefusal::BudgetExceeded { .. })
    ));
    assert_eq!(
        verify_fixed_carrier(&small_dag, 16, 33, true, &rat(1, 100)?)
            .map_err(|e| format!("{e:?}"))?
            .accumulator_container,
        FixedContainer::I128
    );
    assert!(matches!(
        plan_fixed_auto(&small_dag, &rat(1, 100)?, false),
        Err(ErrorBoundRefusal::FixedOverflow { .. })
    ));

    let f64c = NumericCarrier::F64;
    let huge_dag = ldag(
        "huge",
        vec![
            linp(
                0,
                "h",
                BoundInterval {
                    lo: Rat::from_int(Int::pow2(125)),
                    hi: Rat::from_int(Int::pow2(125)),
                },
                f64c,
            ),
            lnode(LoweredOp::Add(0, 0), f64c),
        ],
    );
    assert!(matches!(
        plan_fixed_auto(&huge_dag, &Rat::one(), true),
        Err(ErrorBoundRefusal::FixedOverflow { .. })
    ));

    let coarse = NumericCarrier::Fixed {
        int_bits: 2,
        frac_bits: 2,
        signed: true,
    };
    let psqrt = ldag(
        "psqrt",
        vec![
            linp(0, "x", iv(1, 100, 1, 10)?, coarse),
            lnode(LoweredOp::Const(Rat::zero()), coarse),
            lnode(LoweredOp::Add(0, 1), coarse),
            lnode(LoweredOp::Sqrt(2), coarse),
        ],
    );
    assert!(matches!(
        check_lowered_dag(psqrt, f32c, spec_abs.clone()),
        Err(ErrorBoundRefusal::Singularity { op: "sqrt", .. })
    ));
    let plog = ldag(
        "plog",
        vec![
            linp(0, "x", iv(1, 100, 1, 10)?, coarse),
            lnode(LoweredOp::Const(Rat::zero()), coarse),
            lnode(LoweredOp::Add(0, 1), coarse),
            lnode(LoweredOp::Log(2), coarse),
        ],
    );
    assert!(matches!(
        check_lowered_dag(plog, f32c, spec_abs),
        Err(ErrorBoundRefusal::Singularity { op: "log", .. })
    ));

    let wide_r = Rat::new(Int::pow2(240).add(&Int::one()), Int::from(3))?;
    let tiny_w = Rat::new(Int::pow2(170).add(&Int::one()), Int::pow2(2400))?;
    let edge_dag = ldag(
        "edge",
        vec![
            linp(0, "s1", iv(1, 2, 2, 1)?, f64c),
            linp(1, "s2", iv(-2, 1, -1, 2)?, f64c),
            linp(2, "l1", iv(9, 5, 19, 10)?, f64c),
            linp(3, "l2", iv(3, 5, 7, 10)?, f64c),
            lnode(LoweredOp::Sin(0), f64c),
            lnode(LoweredOp::Sin(1), f64c),
            lnode(LoweredOp::Log(2), f64c),
            lnode(LoweredOp::Log(3), f64c),
            lnode(LoweredOp::Const(wide_r), f64c),
            lnode(LoweredOp::Const(tiny_w.clone()), f64c),
            lnode(LoweredOp::Const(tiny_w.neg()), f64c),
            lnode(LoweredOp::Add(8, 8), f64c),
            lnode(LoweredOp::Add(9, 9), f64c),
            lnode(LoweredOp::Add(10, 10), f64c),
            lnode(LoweredOp::Add(4, 5), f64c),
            lnode(LoweredOp::Add(6, 7), f64c),
            lnode(LoweredOp::Add(14, 15), f64c),
            lnode(LoweredOp::Add(16, 12), f64c),
            lnode(LoweredOp::Add(17, 13), f64c),
            lnode(LoweredOp::Add(18, 11), NumericCarrier::Exact),
        ],
    );
    let _edge_ok = check_lowered_dag(
        edge_dag,
        f64c,
        ApproxSpec {
            abs_err: Some(Rat::from_int(Int::pow2(200))),
            rel_err: None,
            prefer: ApproxPrefer::Default,
            strategy: None,
            span: sp,
        },
    )
    .map_err(|e| format!("{e:?}"))?;
    Ok(())
}

#[test]
fn round2_soundness_regressions_defects_1_to_4() -> TestRes {
    let sp = Span::synthetic();
    let abs_one = ApproxSpec {
        abs_err: Some(Rat::one()),
        rel_err: None,
        prefer: ApproxPrefer::Default,
        strategy: None,
        span: sp,
    };

    // Defect 1: sqrt(x + 0.0) on [2^-80, 2^-79] has positive value lo, e1, and r2; 2^-2060 fails closed.
    let tiny_sq = LoweredNumericDag {
        name: "tiny_sq".to_owned(),
        span: sp,
        nodes: vec![
            LoweredNode {
                op: LoweredOp::Input {
                    index: 0,
                    name: "x".to_owned(),
                    domain: BoundInterval {
                        lo: Rat::new(Int::one(), Int::pow2(80))?,
                        hi: Rat::new(Int::one(), Int::pow2(79))?,
                    },
                },
                carrier: NumericCarrier::F64,
            },
            LoweredNode {
                op: LoweredOp::Const(Rat::zero()),
                carrier: NumericCarrier::F64,
            },
            LoweredNode {
                op: LoweredOp::Add(0, 1),
                carrier: NumericCarrier::F64,
            },
            LoweredNode {
                op: LoweredOp::Sqrt(2),
                carrier: NumericCarrier::F64,
            },
        ],
    };
    let sq_site = check_lowered_dag(tiny_sq, NumericCarrier::F64, abs_one.clone())
        .map_err(|e| format!("{e:?}"))?;
    assert!(sq_site.value_interval.lo.is_positive());
    assert!(sq_site.first_order_error.is_positive());
    assert!(sq_site.remainder_error.is_positive());
    let huge_sq = LoweredNumericDag {
        name: "huge_sq".to_owned(),
        span: sp,
        nodes: vec![
            LoweredNode {
                op: LoweredOp::Const(Rat::new(Int::one(), Int::pow2(2060))?),
                carrier: NumericCarrier::F64,
            },
            LoweredNode {
                op: LoweredOp::Sqrt(0),
                carrier: NumericCarrier::F64,
            },
        ],
    };
    assert!(matches!(
        check_lowered_dag(huge_sq, NumericCarrier::F64, abs_one.clone()),
        Err(ErrorBoundRefusal::Singularity { op: "sqrt", .. })
    ));

    // Defect 2: log(2^300) ≈ 207.94, log(2^-300) ≈ -207.94, log(2^20000) fails closed, large sin/cos -> [-1, 1].
    for (v, lo_b, hi_b) in [
        (Rat::from_int(Int::pow2(300)), 207, 209),
        (Rat::new(Int::one(), Int::pow2(300))?, -209, -207),
    ] {
        let d = LoweredNumericDag {
            name: "log300".to_owned(),
            span: sp,
            nodes: vec![
                LoweredNode {
                    op: LoweredOp::Const(v),
                    carrier: NumericCarrier::F64,
                },
                LoweredNode {
                    op: LoweredOp::Log(0),
                    carrier: NumericCarrier::F64,
                },
            ],
        };
        let site = check_lowered_dag(d, NumericCarrier::F64, abs_one.clone())
            .map_err(|e| format!("{e:?}"))?;
        assert!(site.value_interval.lo >= rat(lo_b, 1)? && site.value_interval.hi <= rat(hi_b, 1)?);
    }
    let log_ov = LoweredNumericDag {
        name: "log_ov".to_owned(),
        span: sp,
        nodes: vec![
            LoweredNode {
                op: LoweredOp::Const(Rat::from_int(Int::pow2(20_000))),
                carrier: NumericCarrier::F64,
            },
            LoweredNode {
                op: LoweredOp::Log(0),
                carrier: NumericCarrier::F64,
            },
        ],
    };
    assert!(matches!(
        check_lowered_dag(log_ov, NumericCarrier::F64, abs_one.clone()),
        Err(ErrorBoundRefusal::Singularity { op: "log", .. })
    ));

    // Defect 3: Fixed(34, 48) * Fixed(34, 48) fits output range [1e9, 4e9] < 2^33
    // but widened product needs 32 + 3 + 96 = 131 > 128 bits -> FixedOverflow.
    let wide_mul = ldag(
        "wide_mul",
        vec![
            linp(
                0,
                "a",
                iv(1_000_000_000, 1, 2_000_000_000, 1)?,
                NumericCarrier::F64,
            ),
            linp(1, "b", iv(1, 1, 2, 1)?, NumericCarrier::F64),
            lnode(LoweredOp::Mul(0, 1), NumericCarrier::F64),
        ],
    );
    assert!(matches!(
        verify_fixed_carrier(&wide_mul, 34, 48, true, &Rat::one()),
        Err(ErrorBoundRefusal::FixedOverflow { .. })
    ));

    // Defect 3 + 4 surface tests: non-exact 0.1f32, prefer:#fixed+relErr, nested block scope,
    // shadowed builtins (sin & abs), non-numeric return type, overflowing literal 1e99999.
    let surface_ok = r#"
@approx(absErr: 1e-4)
nested_scope(x: f64[1.0..=2.0]) -> f64 = ({ local tmp = 1e2; local x = tmp; x }) + x;

@approx(absErr: 1e-2, relErr: 1e-6, prefer: #fixed)
fixed_rel_ok(x: f32[1.0..=2.0]) -> f32 = x * 0.5f32 + 0.25f32;

@approx(absErr: 1e-6, relErr: 1e-2, prefer: #fixed)
fixed_abs_tighter(x: f32[1.0..=2.0]) -> f32 = x * 0.5f32 + 0.25f32;

@approx(absErr: 1e-9)
exact_half(x: f32[0.0..=0.0]) -> f32 = 0.5f32;
"#;
    let ok_rep = check_approx(surface_ok);
    assert!(
        ok_rep.refusals.is_empty(),
        "unexpected: {:?}",
        ok_rep.refusals
    );
    assert_eq!(ok_rep.verified.len(), 4);
    assert_eq!(ok_rep.verified[0].value_interval, iv(101, 1, 102, 1)?);
    let rel_lim = rat(1, 1_000_000)?;
    assert!(
        ok_rep.verified[1]
            .total_rel_error
            .as_ref()
            .is_some_and(|r| *r <= rel_lim)
    );
    assert_eq!(ok_rep.verified[3].total_abs_error, Rat::zero());

    assert!(!is_exact_const_in_carrier(
        &Rat::from_int(Int::pow2(200)),
        NumericCarrier::F32
    ));
    assert!(is_exact_const_in_carrier(
        &Rat::new(Int::one(), Int::pow2(1074))?,
        NumericCarrier::F64
    ));
    assert!(!is_exact_const_in_carrier(
        &Rat::new(Int::one(), Int::pow2(1075))?,
        NumericCarrier::F64
    ));
    assert!(is_exact_const_in_carrier(&rat(1, 2)?, NumericCarrier::F16));
    assert!(is_exact_const_in_carrier(&rat(1, 2)?, NumericCarrier::Bf16));

    let surface_bad = r#"
sin(x: f64) -> f64 = x * 100.0;
abs(x: f64) -> f64 = x;

@approx(absErr: 1e-4)
shadowed_sin(x: f64[0.0..=1.0]) -> f64 = sin(x);

@approx(absErr: 1e-4)
shadowed_abs(x: f64[0.0..=1.0]) -> f64 = abs(x);

@approx(absErr: 1e-9)
non_exact_tenth(x: f32[0.0..=0.0]) -> f32 = 0.1f32;

@approx(absErr: 1e-2, relErr: 1e-6, prefer: #fixed)
fixed_rel_zero(x: f32[-0.5..=0.5]) -> f32 = x + 0.0f32;

@approx(absErr: 1e-4)
bad_bool_ret(x: f64[1.0..=2.0]) -> bool = true;

@approx(absErr: 1e-4)
overflow_lit(x: f64[1.0..=2.0]) -> f64 = x + 1e99999;
"#;
    let bad_rep = check_approx(surface_bad);
    assert_eq!(bad_rep.verified.len(), 0);
    assert_eq!(bad_rep.refusals.len(), 6);
    assert!(matches!(
        bad_rep.refusals[0],
        ErrorBoundRefusal::UnsupportedExpr { .. }
    ));
    assert!(matches!(
        bad_rep.refusals[1],
        ErrorBoundRefusal::UnsupportedExpr { .. }
    ));
    assert!(matches!(
        bad_rep.refusals[2],
        ErrorBoundRefusal::BudgetExceeded { .. }
    ));
    assert!(matches!(
        bad_rep.refusals[3],
        ErrorBoundRefusal::Singularity { op: "relErr", .. }
    ));
    assert!(matches!(
        bad_rep.refusals[4],
        ErrorBoundRefusal::UnsupportedExpr { .. }
    ));
    assert!(matches!(
        bad_rep.refusals[5],
        ErrorBoundRefusal::UnsupportedExpr { .. }
    ));

    // Defect 4 direct-API malformed DAG validation: out-of-order operand, lo > hi, invalid Fixed(0, 60000), zero budget.
    let bad_order = LoweredNumericDag {
        name: "bad_order".to_owned(),
        span: sp,
        nodes: vec![LoweredNode {
            op: LoweredOp::Add(5, 0),
            carrier: NumericCarrier::F64,
        }],
    };
    assert!(matches!(
        check_lowered_dag(bad_order, NumericCarrier::F64, abs_one.clone()),
        Err(ErrorBoundRefusal::UnsupportedExpr { .. })
    ));
    let bad_dom = LoweredNumericDag {
        name: "bad_dom".to_owned(),
        span: sp,
        nodes: vec![LoweredNode {
            op: LoweredOp::Input {
                index: 0,
                name: "x".to_owned(),
                domain: BoundInterval {
                    lo: Rat::one(),
                    hi: Rat::zero(),
                },
            },
            carrier: NumericCarrier::F64,
        }],
    };
    assert!(matches!(
        check_lowered_dag(bad_dom, NumericCarrier::F64, abs_one.clone()),
        Err(ErrorBoundRefusal::UnsupportedExpr { .. })
    ));
    let bad_fixed = LoweredNumericDag {
        name: "bad_fixed".to_owned(),
        span: sp,
        nodes: vec![LoweredNode {
            op: LoweredOp::Const(Rat::zero()),
            carrier: NumericCarrier::Fixed {
                int_bits: 0,
                frac_bits: 60_000,
                signed: true,
            },
        }],
    };
    assert!(matches!(
        check_lowered_dag(bad_fixed, NumericCarrier::F64, abs_one),
        Err(ErrorBoundRefusal::FixedOverflow { .. })
    ));
    assert!(matches!(
        verify_fixed_carrier(&wide_mul, 4, 12, true, &Rat::zero()),
        Err(ErrorBoundRefusal::InvalidBudget { .. })
    ));
    assert!(matches!(
        plan_fixed_auto(&wide_mul, &Rat::zero(), true),
        Err(ErrorBoundRefusal::InvalidBudget { .. })
    ));
    assert!(matches!(
        check_lowered_dag(
            wide_mul.clone(),
            NumericCarrier::F64,
            ApproxSpec {
                abs_err: Some(Rat::zero()),
                rel_err: None,
                prefer: ApproxPrefer::Default,
                strategy: None,
                span: sp
            },
        ),
        Err(ErrorBoundRefusal::InvalidBudget { .. })
    ));
    assert!(matches!(
        check_lowered_dag(
            wide_mul,
            NumericCarrier::F64,
            ApproxSpec {
                abs_err: None,
                rel_err: Some(Rat::zero()),
                prefer: ApproxPrefer::Default,
                strategy: None,
                span: sp
            },
        ),
        Err(ErrorBoundRefusal::InvalidBudget { .. })
    ));
    let neg_adj = ldag(
        "neg_adj",
        vec![
            linp(0, "x", iv(-2, 1, -1, 1)?, NumericCarrier::F32),
            lnode(LoweredOp::Add(0, 0), NumericCarrier::F32),
            lnode(LoweredOp::Neg(1), NumericCarrier::F32),
        ],
    );
    assert!(matches!(
        check_lowered_dag(
            neg_adj,
            NumericCarrier::F32,
            ApproxSpec {
                abs_err: Some(Rat::new(Int::one(), Int::pow2(40))?),
                rel_err: None,
                prefer: ApproxPrefer::Default,
                strategy: None,
                span: sp
            }
        ),
        Err(ErrorBoundRefusal::BudgetExceeded { .. })
    ));
    Ok(())
}
