//! Kernel-oracle emission of the unit pass's runtime rewrites
//! ([`crate::unit_rewrite::UnitRewrite`]), mirroring
//! [`crate::elab::lower_unit_rw`] for the ZIR path. The kernel has one float
//! type (`f64`), so `f32` constants are widened exactly as kernel float
//! literals are.

#![forbid(unsafe_code)]

use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::CanonF64;
use zed_span::Span;
use zed_syntax::ast::ExprId;

use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_step::{KStep, drain_terms, pop_term};
use crate::elab::lower_unit_rw::{UnitRwStep, is_builtin_to};
use crate::unit_rewrite::{RwConst, RwNode, RwOp, UnitRewrite};

impl KernelLowerer<'_> {
    /// Enters `eid`, applying its unit rewrite when one is recorded.
    pub(crate) fn enter_unit_rw(
        &mut self,
        eid: ExprId,
        work: &mut Vec<KStep>,
        vals: &mut Vec<TermId>,
    ) -> Result<(), ElabError> {
        if enter(self, eid, work)? {
            return Ok(());
        }
        self.enter_kexpr(eid, work, vals)
    }

    /// Runs one unit-rewrite worklist step.
    pub(crate) fn run_unit_rw(
        &mut self,
        step: UnitRwStep,
        work: &mut Vec<KStep>,
        vals: &mut Vec<TermId>,
    ) -> Result<(), ElabError> {
        match step {
            UnitRwStep::EnterRaw(eid) => self.enter_kexpr(eid, work, vals),
            UnitRwStep::Finish(eid) => {
                finish(self, eid, vals);
                Ok(())
            }
        }
    }
}

fn enter(
    ctx: &mut KernelLowerer<'_>,
    eid: ExprId,
    work: &mut Vec<KStep>,
) -> Result<bool, ElabError> {
    let Some(rw) = ctx.typed.unit_rewrite(eid) else {
        if is_builtin_to(ctx.ast, ctx.interner, ctx.typed, eid) {
            return Err(ElabError::UnsupportedExpr {
                kind: "unit conversion `.to` without a checked unit plan",
                span: ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic),
            });
        }
        return Ok(false);
    };
    let operands = match rw {
        UnitRewrite::Value { .. } => vec![eid],
        other => other.operands(),
    };
    work.push(KStep::UnitRw(UnitRwStep::Finish(eid)));
    work.push(KStep::PopNonTail);
    for &op in operands.iter().rev() {
        work.push(KStep::UnitRw(UnitRwStep::EnterRaw(op)));
    }
    work.push(KStep::PushNonTail);
    Ok(true)
}

fn finish(ctx: &mut KernelLowerer<'_>, eid: ExprId, vals: &mut Vec<TermId>) {
    let Some(rw) = ctx.typed.unit_rewrite(eid) else {
        return;
    };
    let span = ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
    let inputs = match rw {
        UnitRewrite::Value { .. } => vec![pop_term(vals)],
        other => drain_terms(vals, other.operands().len()),
    };
    let mut out: Vec<TermId> = Vec::with_capacity(rw.prog().nodes.len());
    for node in &rw.prog().nodes {
        let t = match node {
            RwNode::Input(i) => inputs.get(usize::from(*i)).copied().unwrap_or(TermId(0)),
            RwNode::Const(c) => ctx.arena.alloc_spanned(Term::Lit(kernel_const(c)), span),
            RwNode::Prim(op, a, b) => {
                let at = |k: u16| out.get(usize::from(k)).copied().unwrap_or(TermId(0));
                let args = if op.is_unary() {
                    vec![at(*a)]
                } else {
                    vec![at(*a), at(*b)]
                };
                let prim = kernel_prim(*op);
                ctx.arena.alloc_spanned(Term::Prim { prim, args }, span)
            }
        };
        out.push(t);
    }
    vals.push(out.last().copied().unwrap_or(TermId(0)));
}

fn kernel_const(c: &RwConst) -> Value {
    match c {
        RwConst::Int(n) => Value::Int(n.clone()),
        RwConst::Rat(r) => Value::Rat(r.clone()),
        RwConst::F64(b) => Value::F64(CanonF64::new(f64::from_bits(*b))),
        RwConst::F32(b) => Value::F64(CanonF64::new(f64::from(f32::from_bits(*b)))),
        RwConst::Bool(b) => Value::Bool(*b),
        RwConst::Str(s) => Value::Str(s.clone()),
        RwConst::Atom(s) => Value::Atom {
            name: *s,
            payload: Vec::new(),
        },
    }
}

/// Kernel primitive for `op` (`RwOp::Div` is emitted only for integer `BitToByteCeil`).
const fn kernel_prim(op: RwOp) -> Prim {
    match op {
        RwOp::Add => Prim::Add,
        RwOp::Mul => Prim::Mul,
        RwOp::Div => Prim::Div,
        RwOp::Neg => Prim::Neg,
        RwOp::Lt => Prim::Lt,
        RwOp::Le => Prim::Le,
        RwOp::Eq => Prim::Eq,
        RwOp::Ne => Prim::Ne,
    }
}

#[cfg(test)]
mod d2_unit_cov_rw {
    use super::*;
    use zed_hash::ContentAddress;
    use zed_intern::Interner;
    use zed_num::{Int, Rat};
    use zed_syntax::ast::{CallArg, Expr, ExprId};
    use zed_types::TypeId;
    use zed_zir::{ZirType, par_fold_flags};

    use crate::elab::r3_plan_flags::{
        NWAY_MODE_INTERVAL_CLOSED, NWAY_MODE_INTERVAL_HALF_OPEN, NWAY_MODE_JOIN_INNER,
        NWAY_MODE_RANGE_DIFF, NWAY_MODE_RANGE_INTERSECT, NWAY_MODE_RANGE_UNION, NWAY_MODE_ZIP,
        encode_diff_mode, encode_join3_flags, encode_nway_mode, extract_all_arg_sources,
    };
    use crate::elab::reduce_par_lower::{carrier_for_combiner, policy_code_for_carrier};
    use crate::elab::reduce_plan::{ParFoldCombiner, SurfaceFoldPolicy};
    use crate::join::{
        AbsenceTag, CheckedJoinPlan, DiffMode, IntervalOverlapPlan, Join3DomainBounds, Join3Kind,
        Join3Plan, Join3Policy, NWayJoinKind, NWayJoinPlan, NWayJoinShape, RangeAlgebraOp,
        RegionPolicy, RegionPresence,
    };
    use crate::order::SeqOrderFact;

    #[test]
    fn r3_plan_flags_encoders_and_arg_sources_cov() {
        let sp = Span::synthetic();
        let mut interner = Interner::new();
        let sym = interner.intern("x");
        let call_args = vec![
            CallArg {
                label: None,
                value: Some(ExprId(1)),
                span: sp,
            },
            CallArg {
                label: Some(sym),
                value: None,
                span: sp,
            },
        ];
        assert_eq!(
            extract_all_arg_sources(&Expr::MethodCall {
                receiver: ExprId(0),
                method: sym,
                args: call_args.clone(),
            })
            .len(),
            3
        );
        assert_eq!(
            extract_all_arg_sources(&Expr::Call {
                callee: ExprId(0),
                args: call_args,
            })
            .len(),
            2
        );
        assert_eq!(
            extract_all_arg_sources(&Expr::Field {
                receiver: ExprId(0),
                field: sym,
            })
            .len(),
            1
        );
        assert_eq!(
            extract_all_arg_sources(&Expr::SafeField {
                receiver: ExprId(0),
                field: sym,
            })
            .len(),
            1
        );
        assert!(extract_all_arg_sources(&Expr::Bool(true)).is_empty());

        let t0 = TypeId(0);
        let zhash = ContentAddress::from([0u8; 32]);
        for (lp, bp, rp, la, ra, ls, hh) in [
            (
                RegionPolicy::Drop,
                RegionPolicy::Keep,
                RegionPolicy::AssertEmpty,
                AbsenceTag::Omitted,
                AbsenceTag::NoneAtom,
                false,
                false,
            ),
            (
                RegionPolicy::Keep,
                RegionPolicy::AssertEmpty,
                RegionPolicy::Drop,
                AbsenceTag::NotFoundAtom,
                AbsenceTag::Omitted,
                true,
                true,
            ),
        ] {
            let plan = Join3Plan {
                kind: Join3Kind::Inner,
                policy: Join3Policy {
                    left_only: lp,
                    both: bp,
                    right_only: rp,
                },
                bounds: Join3DomainBounds {
                    guarantee: t0,
                    permission: t0,
                    val_ty: t0,
                    result_ty: t0,
                    p_left: t0,
                    p_both: t0,
                    p_right: t0,
                    g_left: t0,
                    g_both: t0,
                    g_right: t0,
                    left_presence: RegionPresence::Maybe,
                    both_presence: RegionPresence::Maybe,
                    right_presence: RegionPresence::Maybe,
                    needs_runtime_assert_empty: false,
                    finite: true,
                    left_absence: la,
                    right_absence: ra,
                },
                output_order: SeqOrderFact::Unknown,
                digest: zhash,
            };
            assert!(encode_join3_flags(&plan, ls, hh) >= 0);
        }
        assert_eq!(encode_diff_mode(DiffMode::Symmetric), 0);
        assert_eq!(encode_diff_mode(DiffMode::LeftOnly), 1);
        assert_eq!(encode_diff_mode(DiffMode::RightOnly), 2);
        assert_eq!(encode_diff_mode(DiffMode::AddedOrChanged), 3);

        let mk_nway = |kind: NWayJoinKind| {
            CheckedJoinPlan::NWay(NWayJoinPlan {
                kind,
                shape: NWayJoinShape::Flat,
                guarantee: t0,
                permission: t0,
                val_ty: t0,
                result_ty: t0,
                slot_absences: Vec::new(),
                needs_runtime_assert_empty: false,
                finite: true,
                output_order: SeqOrderFact::Unknown,
                digest: zhash,
            })
        };
        assert_eq!(encode_nway_mode(&mk_nway(NWayJoinKind::Zip)), NWAY_MODE_ZIP);
        assert_eq!(
            encode_nway_mode(&mk_nway(NWayJoinKind::Inner)),
            NWAY_MODE_JOIN_INNER
        );
        for (ho, exp) in [
            (false, NWAY_MODE_INTERVAL_CLOSED),
            (true, NWAY_MODE_INTERVAL_HALF_OPEN),
        ] {
            assert_eq!(
                encode_nway_mode(&CheckedJoinPlan::IntervalOverlap(IntervalOverlapPlan {
                    half_open: ho,
                    endpoint_ty: t0,
                    overlap_envelope: None,
                    pair_val_ty: t0,
                    provably_empty: false,
                    output_order: SeqOrderFact::Unknown,
                    digest: zhash,
                })),
                exp
            );
        }
        assert_eq!(
            encode_nway_mode(&CheckedJoinPlan::RangeAlgebra {
                op: RangeAlgebraOp::Union,
                endpoint_ty: t0
            }),
            NWAY_MODE_RANGE_UNION
        );
        assert_eq!(
            encode_nway_mode(&CheckedJoinPlan::RangeAlgebra {
                op: RangeAlgebraOp::Intersect,
                endpoint_ty: t0
            }),
            NWAY_MODE_RANGE_INTERSECT
        );
        assert_eq!(
            encode_nway_mode(&CheckedJoinPlan::RangeAlgebra {
                op: RangeAlgebraOp::Diff,
                endpoint_ty: t0
            }),
            NWAY_MODE_RANGE_DIFF
        );
    }

    #[test]
    fn reduce_plan_and_par_lower_tables_cov() {
        for c in [
            ParFoldCombiner::Add,
            ParFoldCombiner::Mul,
            ParFoldCombiner::Min,
            ParFoldCombiner::Max,
            ParFoldCombiner::And,
            ParFoldCombiner::Or,
            ParFoldCombiner::ParAnd,
            ParFoldCombiner::ParOr,
            ParFoldCombiner::BitAnd,
            ParFoldCombiner::BitOr,
            ParFoldCombiner::BitXor,
        ] {
            let _ = c.flag_op();
            let _ = c.kernel_prim();
        }
        assert_eq!(
            carrier_for_combiner(&ZirType::Int, ParFoldCombiner::Add),
            Some(par_fold_flags::carrier::INT)
        );
        assert_eq!(
            carrier_for_combiner(&ZirType::F64, ParFoldCombiner::Mul),
            Some(par_fold_flags::carrier::F64)
        );
        assert_eq!(
            carrier_for_combiner(&ZirType::Bool, ParFoldCombiner::ParAnd),
            Some(par_fold_flags::carrier::BOOL)
        );
        assert_eq!(
            carrier_for_combiner(&ZirType::Str, ParFoldCombiner::Add),
            None
        );

        assert_eq!(
            policy_code_for_carrier(
                SurfaceFoldPolicy::CanonicalTree,
                par_fold_flags::carrier::INT,
                ParFoldCombiner::Add
            ),
            Some(par_fold_flags::policy::CANONICAL_TREE)
        );
        assert_eq!(
            policy_code_for_carrier(
                SurfaceFoldPolicy::Compensated,
                par_fold_flags::carrier::F64,
                ParFoldCombiner::Add
            ),
            Some(par_fold_flags::policy::COMPENSATED_F64)
        );
        assert_eq!(
            policy_code_for_carrier(
                SurfaceFoldPolicy::Exact,
                par_fold_flags::carrier::AUTO,
                ParFoldCombiner::Add
            ),
            Some(par_fold_flags::policy::EXACT_F64)
        );
        assert_eq!(
            policy_code_for_carrier(
                SurfaceFoldPolicy::Exact,
                par_fold_flags::carrier::INT,
                ParFoldCombiner::Mul
            ),
            None
        );
    }

    #[test]
    fn block_plan_and_block_norm_diverging_tail_cov() {
        use crate::elab::block_elab::block_norm::try_plan_diverging_tail;
        use crate::elab::block_plan::expr_always_returns;
        use zed_span::FileId;
        use zed_syntax::{
            ast::{Decl, Expr},
            parse_module,
        };

        let src = r#"
f1(c: bool, x: int) -> int { if c { return x; } else { return 0; } }
f2(c: bool, x: int) -> int { if c { return x; } else { x } }
f3(c: bool, x: int) -> int { if c { x } else { return 0; } }
f4(c: bool, x: int) -> int { if c { return x; } }
f5(c: bool, x: int) -> int { if c { x } }
f6(n: int) -> int { match n { 0 -> { return 1; }, _ -> { return 2; } } }
f7(n: int) -> int { match n { 0 -> { return 1; }, _ -> 2 } }
"#;
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        let sp = Span::synthetic();
        for &did in &parsed.top_decls {
            if let Some(Decl::Function { body, .. }) = parsed.arena.decl(did) {
                let _ = expr_always_returns(&parsed.arena, *body);
                if let Some(Expr::Block { tail: Some(t), .. }) = parsed.arena.expr(*body) {
                    let _ = expr_always_returns(&parsed.arena, *t);
                    let _ = try_plan_diverging_tail(&parsed.arena, *t, *body, sp);
                }
            }
        }
    }

    #[test]
    fn kernel_unit_rw_const_and_prim_all_variants() {
        let mut interner = Interner::new();
        let sym = interner.intern("unit_ok");
        assert!(matches!(
            kernel_const(&RwConst::Int(Int::from(7))),
            Value::Int(_)
        ));
        assert!(matches!(
            kernel_const(&RwConst::Rat(Rat::from_int(Int::from(3)))),
            Value::Rat(_)
        ));
        assert!(matches!(
            kernel_const(&RwConst::F64(1.5f64.to_bits())),
            Value::F64(_)
        ));
        assert!(matches!(
            kernel_const(&RwConst::F32(2.5f32.to_bits())),
            Value::F64(_)
        ));
        assert!(matches!(
            kernel_const(&RwConst::Bool(true)),
            Value::Bool(true)
        ));
        assert!(matches!(
            kernel_const(&RwConst::Str("km".into())),
            Value::Str(_)
        ));
        assert!(
            matches!(kernel_const(&RwConst::Atom(sym)), Value::Atom { name, .. } if name == sym)
        );

        assert_eq!(kernel_prim(RwOp::Add), Prim::Add);
        assert_eq!(kernel_prim(RwOp::Mul), Prim::Mul);
        assert_eq!(kernel_prim(RwOp::Div), Prim::Div);
        assert_eq!(kernel_prim(RwOp::Neg), Prim::Neg);
        assert_eq!(kernel_prim(RwOp::Lt), Prim::Lt);
        assert_eq!(kernel_prim(RwOp::Le), Prim::Le);
        assert_eq!(kernel_prim(RwOp::Eq), Prim::Eq);
        assert_eq!(kernel_prim(RwOp::Ne), Prim::Ne);
    }
}
