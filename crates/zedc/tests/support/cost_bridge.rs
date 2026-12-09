//! Preserve variables, growth rates and claim relations across the verifier boundary.
#![forbid(unsafe_code)]
use super::*;

#[test]
fn bridge_preserves_all_sizes_and_growth_rates() -> anyhow::Result<()> {
    for (src, dst) in [
        (CheckVar::Param(1), SizeVar::Param(1)),
        (CheckVar::Len(2), SizeVar::Len(2)),
        (CheckVar::Card(3), SizeVar::Card(3)),
        (CheckVar::ShapeDim(4, 5), SizeVar::ShapeDim(4, 5)),
        (CheckVar::FieldSize(6, 7), SizeVar::FieldSize(6, 7)),
    ] {
        assert_eq!(bridge_expr(&CheckExpr::var(src)), CostExpr::var(dst));
        assert_eq!(
            bridge_expr(&CheckExpr::log_var(src)),
            CostExpr::log_var(dst)
        );
        let expr = bridge_expr(&CheckExpr::exp_var(src, 3u64.into(), 2));
        let CostExpr::Sum(terms) = expr else {
            anyhow::bail!("expected exponential term");
        };
        assert_eq!(terms.len(), 1);
        assert_eq!(
            terms[0].monomial.exps,
            vec![ExpFactor {
                var: dst,
                var_power: 2,
                base: 3u64.into()
            }]
        );
    }
    for (src, dst) in [
        (CheckKind::BigO, CostClaimKind::BigO),
        (CheckKind::LittleO, CostClaimKind::LittleO),
        (CheckKind::AtMost, CostClaimKind::AtMost),
    ] {
        let c = bridge_claim(&CheckClaim {
            kind: src,
            bound: CheckExpr::Unbounded,
        });
        assert_eq!(
            c,
            CostClaim {
                kind: dst,
                bound: CostExpr::Unbounded
            }
        );
    }
    Ok(())
}
