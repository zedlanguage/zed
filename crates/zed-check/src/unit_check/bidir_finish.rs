//! Post-order evaluation steps for [`super::bidir_eval::check_unit_expr`].

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::units::{GradedUnit, Unit};
use zed_domains::units_affine::NumericKind;
use zed_intern::{Interner, SymId};

use super::E_UNIT_MISMATCH;
use super::attach::{
    UnitDeclAnnotation, check_decl_unit_spec, check_with_units, check_without_units,
};
use super::bidir::{UnitExprId, check_strict_unit_match, format_const_num, pop_n, pop_qty};
use super::bidir_eval::{EvalState, WorkItem};
use super::convert::{check_arg_rescale, check_explicit_to, check_unit_comparison};
use super::model::{
    AssumedUnitPosition, QuantityType, RescaleSite, UnitOrigin, describe_opt_graded,
};
use super::ops::{check_len_refinement, check_range_bounds, check_ternary_op, check_unary_op};
use super::ops_bin::check_binary_op_plan;
use super::poly_call::instantiate_poly_call;

pub(super) fn finish_step(
    st: &mut EvalState<'_>,
    step: WorkItem,
    interner: &mut Interner,
) -> Result<(), Box<DiagDoc>> {
    match step {
        WorkItem::FinishWithUnits { id, unit_text } => {
            let base = pop_qty(&mut st.vals);
            let q = check_with_units(st.env, &base, &unit_text, interner, st.arena.span(id))?;
            st.vals.push(q);
            Ok(())
        }
        WorkItem::FinishWithoutUnits { id, unit_text } => {
            let base = pop_qty(&mut st.vals);
            let q = check_without_units(
                st.env,
                &base,
                &unit_text,
                false,
                interner,
                st.arena.span(id),
            )?;
            st.vals.push(q);
            Ok(())
        }
        WorkItem::FinishTo { id, target_text } => {
            let base = pop_qty(&mut st.vals);
            let conv = check_explicit_to(st.env, &base, &target_text, interner, st.arena.span(id))?;
            st.vals.push(conv.result.clone());
            st.out.conversions.push((id, conv));
            Ok(())
        }
        WorkItem::FinishUnary { id, op } => {
            let arg = pop_qty(&mut st.vals);
            let q = check_unary_op(st.env, &op, &arg, interner, st.arena.span(id))?;
            st.vals.push(q);
            Ok(())
        }
        WorkItem::FinishBinary { id, op } => {
            let rhs = pop_qty(&mut st.vals);
            let lhs = pop_qty(&mut st.vals);
            let checked =
                check_binary_op_plan(st.env, op, &lhs, &rhs, interner, st.arena.span(id))?;
            if let Some(scale) = checked.point_scale {
                st.out.point_scales.push((id, scale));
            }
            st.vals.push(checked.ty);
            Ok(())
        }
        other => finish_op_or_call_step(st, other, interner),
    }
}

fn finish_op_or_call_step(
    st: &mut EvalState<'_>,
    step: WorkItem,
    interner: &mut Interner,
) -> Result<(), Box<DiagDoc>> {
    match step {
        WorkItem::FinishCmp { id, op } => {
            let rhs = pop_qty(&mut st.vals);
            let lhs = pop_qty(&mut st.vals);
            let cmp = check_unit_comparison(st.env, &lhs, &rhs, op, interner, st.arena.span(id))?;
            st.out.comparisons.push((id, cmp));
            st.vals.push(QuantityType::unitless(NumericKind::Int));
            Ok(())
        }
        WorkItem::FinishTernary { id, op } => {
            let c = pop_qty(&mut st.vals);
            let b = pop_qty(&mut st.vals);
            let a = pop_qty(&mut st.vals);
            let q = check_ternary_op(st.env, op, &a, &b, &c, interner, st.arena.span(id))?;
            st.vals.push(q);
            Ok(())
        }
        WorkItem::FinishRange(id) => {
            let high = pop_qty(&mut st.vals);
            let low = pop_qty(&mut st.vals);
            let q = check_range_bounds(st.env, &low, &high, interner, st.arena.span(id))?;
            st.vals.push(q);
            Ok(())
        }
        WorkItem::FinishLenRef(id) => {
            let bound = pop_qty(&mut st.vals);
            let len_q = pop_qty(&mut st.vals);
            let q = check_len_refinement(st.env, &len_q, &bound, interner, st.arena.span(id))?;
            st.vals.push(q);
            Ok(())
        }
        WorkItem::FinishCallConcrete { id, callee, argc } => {
            finish_call_concrete(st, id, callee, argc, interner)
        }
        WorkItem::FinishCallPoly { id, callee, argc } => {
            finish_call_poly(st, id, callee, argc, interner)
        }
        WorkItem::FinishStructInit {
            id,
            struct_name,
            field_names,
        } => finish_struct_init(st, id, struct_name, &field_names, interner),
        WorkItem::FinishMorphismIndex {
            id,
            key_numeric,
            key_unit,
        } => finish_single_rescale(
            st,
            id,
            key_numeric,
            &key_unit,
            RescaleSite::MorphismKey,
            interner,
        ),
        WorkItem::FinishAnnotArg {
            id,
            expected_numeric,
            expected_unit,
        } => finish_single_rescale(
            st,
            id,
            expected_numeric,
            &expected_unit,
            RescaleSite::AnnotationArg,
            interner,
        ),
        other => finish_scope_or_meta_step(st, other, interner),
    }
}

fn finish_call_poly(
    st: &mut EvalState<'_>,
    id: UnitExprId,
    callee: SymId,
    argc: usize,
    interner: &Interner,
) -> Result<(), Box<DiagDoc>> {
    let args = pop_n(&mut st.vals, argc);
    let Some(scheme) = st.ctx.poly_fns.get(&callee) else {
        return Err(Box::new(DiagDoc::error(
            E_UNIT_MISMATCH,
            st.arena.span(id),
            "unknown polymorphic unit function",
        )));
    };
    let inst = instantiate_poly_call(st.env, scheme, &args, interner, st.arena.span(id))?;
    st.vals.push(inst.result.clone());
    st.out.poly_calls.push((id, inst));
    Ok(())
}

fn finish_single_rescale(
    st: &mut EvalState<'_>,
    id: UnitExprId,
    expected_numeric: NumericKind,
    expected_unit: &GradedUnit,
    site: RescaleSite,
    interner: &Interner,
) -> Result<(), Box<DiagDoc>> {
    let arg = pop_qty(&mut st.vals);
    let resc = check_arg_rescale(
        st.env,
        &arg,
        Some(expected_unit),
        expected_numeric,
        false,
        site,
        interner,
        st.arena.span(id),
    )?;
    st.vals.push(resc.result.clone());
    st.out.rescales.push((id, resc));
    Ok(())
}

fn finish_scope_or_meta_step(
    st: &mut EvalState<'_>,
    step: WorkItem,
    interner: &mut Interner,
) -> Result<(), Box<DiagDoc>> {
    match step {
        WorkItem::BindLetInit {
            id,
            name,
            declared_units,
            declared_assumed,
            body,
        } => {
            let init_q = pop_qty(&mut st.vals);
            let span = st.arena.span(id);
            let spec = UnitDeclAnnotation {
                units_text: declared_units.as_deref(),
                assumed_units_text: declared_assumed.as_deref(),
                position: AssumedUnitPosition::LocalBinding,
                span,
            };
            let decl_u = check_decl_unit_spec(st.env, &spec, interner)?;
            let bound = if let Some(exp_g) = decl_u {
                check_strict_unit_match(
                    st.env,
                    &init_q,
                    Some(&exp_g),
                    init_q.numeric,
                    interner,
                    span,
                )?
            } else {
                init_q
            };
            st.out.bound_vars.insert(name, bound.clone());
            let prev = st.scope.insert(name, bound);
            st.work.push(WorkItem::PopLetScope { id, name, prev });
            st.work.push(WorkItem::Enter(body));
            Ok(())
        }
        WorkItem::PopLetScope { name, prev, .. } => {
            if let Some(old) = prev {
                st.scope.insert(name, old);
            } else {
                st.scope.remove(&name);
            }
            Ok(())
        }
        WorkItem::FinishIf(id) => finish_if(st, id, interner),
        WorkItem::FinishReadUnits(id) => {
            let inner = pop_qty(&mut st.vals);
            let rendered = st.env.format_unit_diag(&inner.effective_unit(), interner);
            st.out.unit_reads.push((id, rendered));
            st.vals.push(QuantityType::unitless(NumericKind::Int));
            Ok(())
        }
        WorkItem::FinishInterpolate(id) => {
            let inner = pop_qty(&mut st.vals);
            let num_s = format_const_num(inner.const_val.as_ref());
            let formatted = st.env.format_interp_value(&num_s, &inner, interner);
            st.out.interpolations.push((id, formatted));
            st.vals.push(QuantityType::unitless(NumericKind::Int));
            Ok(())
        }
        WorkItem::FinishOpaque { argc, result, .. } => {
            pop_n(&mut st.vals, argc);
            st.vals.push(result);
            Ok(())
        }
        _ => Ok(()),
    }
}

fn finish_if(
    st: &mut EvalState<'_>,
    id: UnitExprId,
    interner: &Interner,
) -> Result<(), Box<DiagDoc>> {
    let else_q = pop_qty(&mut st.vals);
    let then_q = pop_qty(&mut st.vals);
    let _cond_q = pop_qty(&mut st.vals);
    let span = st.arena.span(id);
    if then_q.numeric != else_q.numeric {
        return Err(Box::new(DiagDoc::error(
            E_UNIT_MISMATCH,
            span,
            format!(
                "numeric mismatch across `if`/`else` branches: `{}` vs `{}`",
                then_q.numeric.name(),
                else_q.numeric.name()
            ),
        )));
    }
    let out_q = match (&then_q.unit, &else_q.unit) {
        (None, None) => QuantityType::unitless(then_q.numeric),
        (None, Some(g)) | (Some(g), None) if !g.assumed && g.unit.is_dimensionless_unkinded() => {
            QuantityType {
                numeric: then_q.numeric,
                unit: Some(GradedUnit::strict(Unit::one())),
                origin: UnitOrigin::Derived,
                written: None,
                const_val: None,
                int_bounds: None,
            }
        }
        (Some(tg), Some(eg)) if tg.unit == eg.unit => QuantityType {
            numeric: then_q.numeric,
            unit: Some(GradedUnit {
                unit: tg.unit.clone(),
                assumed: tg.assumed && eg.assumed,
            }),
            origin: UnitOrigin::Derived,
            written: None,
            const_val: None,
            int_bounds: None,
        },
        _ => {
            let then_s = describe_opt_graded(st.env, then_q.unit.as_ref(), interner);
            let else_s = describe_opt_graded(st.env, else_q.unit.as_ref(), interner);
            return Err(Box::new(DiagDoc::error(
                E_UNIT_MISMATCH,
                span,
                format!(
                    "unit mismatch across `if`/`else` branches: `{then_s}` vs `{else_s}` (branches \
                        require exact unit agreement and never implicitly adopt or rescale)"
                ),
            )));
        }
    };
    st.vals.push(out_q);
    Ok(())
}

fn finish_call_concrete(
    st: &mut EvalState<'_>,
    id: UnitExprId,
    callee: SymId,
    argc: usize,
    interner: &Interner,
) -> Result<(), Box<DiagDoc>> {
    let span = st.arena.span(id);
    let args = pop_n(&mut st.vals, argc);
    let Some(sig) = st.ctx.fns.get(&callee) else {
        return Err(Box::new(DiagDoc::error(
            E_UNIT_MISMATCH,
            span,
            "unknown unit-checked function",
        )));
    };
    if args.len() != sig.params.len() {
        return Err(Box::new(DiagDoc::error(
            E_UNIT_MISMATCH,
            span,
            format!(
                "expected {} argument(s), found {}",
                sig.params.len(),
                args.len()
            ),
        )));
    }
    for (p, a) in sig.params.iter().zip(&args) {
        let resc = check_arg_rescale(
            st.env,
            a,
            p.unit.as_ref(),
            p.numeric,
            false,
            RescaleSite::Parameter,
            interner,
            span,
        )?;
        st.out.rescales.push((id, resc));
    }
    let ret_q = match &sig.ret_unit {
        Some(g) => QuantityType {
            numeric: sig.ret_numeric,
            unit: Some(g.clone()),
            origin: UnitOrigin::Derived,
            written: None,
            const_val: None,
            int_bounds: None,
        },
        None => QuantityType::unitless(sig.ret_numeric),
    };
    st.vals.push(ret_q);
    Ok(())
}

fn finish_struct_init(
    st: &mut EvalState<'_>,
    id: UnitExprId,
    struct_name: SymId,
    field_names: &[SymId],
    interner: &Interner,
) -> Result<(), Box<DiagDoc>> {
    let span = st.arena.span(id);
    let field_vals = pop_n(&mut st.vals, field_names.len());
    let Some(sig) = st.ctx.structs.get(&struct_name) else {
        return Err(Box::new(DiagDoc::error(
            E_UNIT_MISMATCH,
            span,
            "unknown unit-checked struct",
        )));
    };
    if field_vals.len() != sig.fields.len() {
        return Err(Box::new(DiagDoc::error(
            E_UNIT_MISMATCH,
            span,
            format!(
                "struct field count mismatch: expected {}, found {}",
                sig.fields.len(),
                field_vals.len()
            ),
        )));
    }
    for ((fspec, &fname), fval) in sig.fields.iter().zip(field_names).zip(&field_vals) {
        if fspec.name != fname {
            return Err(Box::new(DiagDoc::error(
                E_UNIT_MISMATCH,
                span,
                "struct field name mismatch",
            )));
        }
        let resc = check_arg_rescale(
            st.env,
            fval,
            fspec.unit.as_ref(),
            fspec.numeric,
            false,
            RescaleSite::StructField,
            interner,
            span,
        )?;
        st.out.rescales.push((id, resc));
    }
    st.vals.push(QuantityType::unitless(NumericKind::Int));
    Ok(())
}
