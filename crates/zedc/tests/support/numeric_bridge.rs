//! Preserve rounding carriers, operand order and budget types in numeric certificates.
#![forbid(unsafe_code)]
use super::*;
use zed_check::error_bounds::{ApproxPrefer, LoweredNode};
use zed_span::Span;

#[test]
fn numeric_operations_and_formats_are_lossless() {
    use FpOp as F;
    use LoweredOp as L;
    let fixed = NumericCarrier::Fixed {
        int_bits: 3,
        frac_bits: 12,
        signed: true,
    };
    let formats = [
        (NumericCarrier::Exact, FpFormat::Exact),
        (NumericCarrier::F16, FpFormat::F16),
        (NumericCarrier::Bf16, FpFormat::Bf16),
        (NumericCarrier::F32, FpFormat::F32),
        (NumericCarrier::F64, FpFormat::F64),
        (fixed, FpFormat::Fixed(FixedFormat::signed(3, 12))),
    ];
    let lo = NumericCarrier::F64.unit_roundoff();
    let hi = NumericCarrier::F32.unit_roundoff();
    let ops = [
        (
            L::Input {
                index: 7,
                name: "x".into(),
                domain: zed_check::error_bounds::BoundInterval {
                    lo: lo.clone(),
                    hi: hi.clone(),
                },
            },
            F::Input {
                index: 7,
                domain: RatInterval { lo: lo.clone(), hi },
            },
        ),
        (L::Const(lo.clone()), F::Const(lo)),
        (L::Neg(1), F::Neg(1)),
        (L::Abs(2), F::Abs(2)),
        (L::Add(0, 1), F::Add(0, 1)),
        (L::Sub(2, 1), F::Sub(2, 1)),
        (L::Mul(3, 2), F::Mul(3, 2)),
        (L::Div(1, 3), F::Div(1, 3)),
        (L::Fma(3, 1, 2), F::Fma(3, 1, 2)),
        (L::Sqrt(4), F::Sqrt(4)),
        (L::Exp(5), F::Exp(5)),
        (L::Log(6), F::Log(6)),
        (L::Sin(7), F::Sin(7)),
        (L::Cos(8), F::Cos(8)),
    ];
    for (carrier, expected) in formats {
        let dag = LoweredNumericDag {
            span: Span::synthetic(),
            name: "numeric".into(),
            nodes: ops
                .iter()
                .map(|(op, _)| LoweredNode {
                    op: op.clone(),
                    carrier,
                })
                .collect(),
        };
        let actual = lowered_to_fptaylor(&dag);
        for (n, (_, op)) in actual.nodes.iter().zip(&ops) {
            assert_eq!(n, &FpNode::new(op.clone(), expected));
        }
    }
}

#[test]
fn tolerances_retain_their_kind() {
    let mut spec = ApproxSpec {
        abs_err: None,
        rel_err: None,
        prefer: ApproxPrefer::Default,
        strategy: None,
        span: Span::synthetic(),
    };
    assert!(spec_to_budget(&spec).is_err());
    let tolerance = NumericCarrier::F32.unit_roundoff();
    spec.rel_err = Some(tolerance.clone());
    assert!(matches!(spec_to_budget(&spec), Ok(ErrorBudget::Rel(r)) if r == tolerance));
    spec.abs_err = Some(tolerance.clone());
    assert!(
        matches!(spec_to_budget(&spec), Ok(ErrorBudget::Both { abs, rel }) if abs == tolerance && rel == tolerance)
    );
    spec.rel_err = None;
    assert!(matches!(spec_to_budget(&spec), Ok(ErrorBudget::Abs(a)) if a == tolerance));
}
