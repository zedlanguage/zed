//! Iterative bidirectional physical-unit evaluator entry point and pre-order
//! work-stack expansion over [`super::UnitArena`] (`O(|AST|)` time, zero native
//! AST recursion, `§4.1`, `§4.6`–`§4.13`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::units::GradedUnit;
use zed_domains::units_affine::{CmpKind, NumericKind};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};

use super::attach::{UnitDeclAnnotation, check_decl_unit_spec};
use super::bidir::{
    CheckedUnitExpr, CheckedUnitFn, UnitArena, UnitCheckContext, UnitCheckMode, UnitExpr,
    UnitExprId, UnitFnDecl, apply_check_mode, pop_qty,
};
use super::bidir_finish::finish_step;
use super::model::{AssumedUnitPosition, QuantityType, UnitFnParam, UnitFnSig, UnitOrigin};
use super::ops::{BinaryUnitOp, TernaryUnitOp, UnaryUnitOp};
use super::{E_UNIT_MISMATCH, UnitCheckEnv};

pub(super) enum WorkItem {
    Enter(UnitExprId),
    FinishWithUnits {
        id: UnitExprId,
        unit_text: String,
    },
    FinishWithoutUnits {
        id: UnitExprId,
        unit_text: String,
    },
    FinishTo {
        id: UnitExprId,
        target_text: String,
    },
    FinishUnary {
        id: UnitExprId,
        op: UnaryUnitOp,
    },
    FinishBinary {
        id: UnitExprId,
        op: BinaryUnitOp,
    },
    FinishCmp {
        id: UnitExprId,
        op: CmpKind,
    },
    FinishTernary {
        id: UnitExprId,
        op: TernaryUnitOp,
    },
    FinishRange(UnitExprId),
    FinishLenRef(UnitExprId),
    FinishCallConcrete {
        id: UnitExprId,
        callee: SymId,
        argc: usize,
    },
    FinishCallPoly {
        id: UnitExprId,
        callee: SymId,
        argc: usize,
    },
    FinishStructInit {
        id: UnitExprId,
        struct_name: SymId,
        field_names: Vec<SymId>,
    },
    FinishMorphismIndex {
        id: UnitExprId,
        key_numeric: NumericKind,
        key_unit: GradedUnit,
    },
    FinishAnnotArg {
        id: UnitExprId,
        expected_numeric: NumericKind,
        expected_unit: GradedUnit,
    },
    BindLetInit {
        id: UnitExprId,
        name: SymId,
        declared_units: Option<String>,
        declared_assumed: Option<String>,
        body: UnitExprId,
    },
    PopLetScope {
        id: UnitExprId,
        name: SymId,
        prev: Option<QuantityType>,
    },
    FinishIf(UnitExprId),
    FinishReadUnits(UnitExprId),
    FinishInterpolate(UnitExprId),
    FinishOpaque {
        id: UnitExprId,
        argc: usize,
        result: QuantityType,
    },
}

impl WorkItem {
    const fn finished_id(&self) -> Option<UnitExprId> {
        match *self {
            Self::Enter(_) | Self::BindLetInit { .. } => None,
            Self::FinishWithUnits { id, .. }
            | Self::FinishWithoutUnits { id, .. }
            | Self::FinishTo { id, .. }
            | Self::FinishUnary { id, .. }
            | Self::FinishBinary { id, .. }
            | Self::FinishCmp { id, .. }
            | Self::FinishTernary { id, .. }
            | Self::FinishRange(id)
            | Self::FinishLenRef(id)
            | Self::FinishCallConcrete { id, .. }
            | Self::FinishCallPoly { id, .. }
            | Self::FinishStructInit { id, .. }
            | Self::FinishMorphismIndex { id, .. }
            | Self::FinishAnnotArg { id, .. }
            | Self::PopLetScope { id, .. }
            | Self::FinishIf(id)
            | Self::FinishReadUnits(id)
            | Self::FinishInterpolate(id)
            | Self::FinishOpaque { id, .. } => Some(id),
        }
    }
}

pub(super) struct EvalState<'a> {
    pub(super) env: &'a mut UnitCheckEnv,
    pub(super) arena: &'a UnitArena,
    pub(super) ctx: &'a UnitCheckContext,
    pub(super) scope: FastHashMap<SymId, QuantityType>,
    pub(super) work: Vec<WorkItem>,
    pub(super) vals: Vec<QuantityType>,
    pub(super) out: CheckedUnitExpr,
}

/// Checks `root` bidirectionally in strictly iterative `O(|AST|)` time (`§4.1`, `§4.6`–`§4.13`).
pub fn check_unit_expr(
    env: &mut UnitCheckEnv,
    arena: &UnitArena,
    ctx: &UnitCheckContext,
    root: UnitExprId,
    mode: &UnitCheckMode,
    interner: &mut Interner,
) -> Result<CheckedUnitExpr, Box<DiagDoc>> {
    let mut st = EvalState {
        env,
        arena,
        ctx,
        scope: ctx.vars.clone(),
        work: vec![WorkItem::Enter(root)],
        vals: Vec::new(),
        out: CheckedUnitExpr {
            ty: QuantityType::unitless(NumericKind::Int),
            rescales: Vec::new(),
            conversions: Vec::new(),
            comparisons: Vec::new(),
            point_scales: Vec::new(),
            poly_calls: Vec::new(),
            unit_reads: Vec::new(),
            interpolations: Vec::new(),
            node_quantities: FastHashMap::default(),
            bound_vars: FastHashMap::default(),
        },
    };
    while let Some(step) = st.work.pop() {
        match step {
            WorkItem::Enter(id) => enter_node(&mut st, id)?,
            other => {
                let fid = other.finished_id();
                finish_step(&mut st, other, interner)?;
                if let (Some(id), Some(q)) = (fid, st.vals.last()) {
                    st.out.node_quantities.insert(id, q.clone());
                }
            }
        }
    }
    let synth = pop_qty(&mut st.vals);
    let root_span = arena.span(root);
    st.out.ty = apply_check_mode(
        st.env,
        root,
        synth,
        mode,
        &mut st.out.rescales,
        interner,
        root_span,
    )?;
    st.out.node_quantities.insert(root, st.out.ty.clone());
    Ok(st.out)
}

/// Checks a complete function declaration's parameters, return unit spec, and body
/// in strict `Check` mode (`§4.6`, `§4.7`: return values remain strict!).
pub fn check_unit_fn_decl(
    env: &mut UnitCheckEnv,
    arena: &UnitArena,
    ctx: &UnitCheckContext,
    decl: &UnitFnDecl<'_>,
    interner: &mut Interner,
) -> Result<CheckedUnitFn, Box<DiagDoc>> {
    let mut fn_ctx = ctx.clone();
    let mut params = Vec::with_capacity(decl.params.len());
    for p in &decl.params {
        let spec = UnitDeclAnnotation {
            units_text: p.units_text,
            assumed_units_text: p.assumed_units_text,
            position: AssumedUnitPosition::ParamOrStructField,
            span: p.span,
        };
        let graded = check_decl_unit_spec(env, &spec, interner)?;
        let body_qty = match &graded {
            Some(g) => QuantityType::strict(p.numeric, g.unit.clone(), UnitOrigin::Written),
            None => QuantityType::unitless(p.numeric),
        };
        fn_ctx.vars.insert(p.name, body_qty);
        params.push(UnitFnParam {
            name: p.name,
            numeric: p.numeric,
            unit: graded,
        });
    }
    let ret_spec = UnitDeclAnnotation {
        units_text: decl.ret_units,
        assumed_units_text: decl.ret_assumed,
        position: AssumedUnitPosition::ResultType,
        span: decl.span,
    };
    let ret_unit = check_decl_unit_spec(env, &ret_spec, interner)?;
    let mode = UnitCheckMode::Check {
        expected_numeric: decl.ret_numeric,
        expected_unit: ret_unit.clone(),
        rescale_site: None,
    };
    let body = check_unit_expr(env, arena, &fn_ctx, decl.body, &mode, interner)?;
    let sig = UnitFnSig {
        name: decl.name,
        params,
        ret_numeric: decl.ret_numeric,
        ret_unit,
    };
    Ok(CheckedUnitFn { sig, body })
}

fn enter_node(st: &mut EvalState<'_>, id: UnitExprId) -> Result<(), Box<DiagDoc>> {
    let span = st.arena.span(id);
    let Some(expr) = st.arena.get(id) else {
        return Err(Box::new(DiagDoc::error(
            E_UNIT_MISMATCH,
            span,
            "missing expression node in unit arena",
        )));
    };
    match expr {
        UnitExpr::Lit(q) => {
            st.out.node_quantities.insert(id, q.clone());
            st.vals.push(q.clone());
        }
        UnitExpr::Var(sym) => {
            let Some(q) = st.scope.get(sym) else {
                return Err(Box::new(DiagDoc::error(
                    E_UNIT_MISMATCH,
                    span,
                    "unbound variable in unit check scope",
                )));
            };
            st.out.node_quantities.insert(id, q.clone());
            st.vals.push(q.clone());
        }
        UnitExpr::WithUnits { inner, unit_text } => {
            push_single(
                st,
                WorkItem::FinishWithUnits {
                    id,
                    unit_text: unit_text.clone(),
                },
                *inner,
            );
        }
        UnitExpr::WithoutUnits { inner, unit_text } => {
            push_single(
                st,
                WorkItem::FinishWithoutUnits {
                    id,
                    unit_text: unit_text.clone(),
                },
                *inner,
            );
        }
        UnitExpr::To { inner, target_text } => {
            push_single(
                st,
                WorkItem::FinishTo {
                    id,
                    target_text: target_text.clone(),
                },
                *inner,
            );
        }
        UnitExpr::Unary { op, operand } => {
            push_single(st, WorkItem::FinishUnary { id, op: op.clone() }, *operand);
        }
        UnitExpr::Binary { op, lhs, rhs } => {
            push_pair(st, WorkItem::FinishBinary { id, op: *op }, *lhs, *rhs);
        }
        UnitExpr::Cmp { op, lhs, rhs } => {
            push_pair(st, WorkItem::FinishCmp { id, op: *op }, *lhs, *rhs);
        }
        UnitExpr::Ternary { op, a, b, c } => {
            st.work.push(WorkItem::FinishTernary { id, op: *op });
            st.work.push(WorkItem::Enter(*c));
            st.work.push(WorkItem::Enter(*b));
            st.work.push(WorkItem::Enter(*a));
        }
        other => enter_compound_node(st, id, other),
    }
    Ok(())
}

fn enter_compound_node(st: &mut EvalState<'_>, id: UnitExprId, expr: &UnitExpr) {
    match expr {
        UnitExpr::Range { low, high } => push_pair(st, WorkItem::FinishRange(id), *low, *high),
        UnitExpr::LenRefinement {
            len_expr,
            bound_expr,
        } => push_pair(st, WorkItem::FinishLenRef(id), *len_expr, *bound_expr),
        UnitExpr::CallConcrete { callee, args } => {
            let w = WorkItem::FinishCallConcrete {
                id,
                callee: *callee,
                argc: args.len(),
            };
            push_call_args(st, w, args);
        }
        UnitExpr::CallPoly { callee, args } => {
            let w = WorkItem::FinishCallPoly {
                id,
                callee: *callee,
                argc: args.len(),
            };
            push_call_args(st, w, args);
        }
        UnitExpr::StructInit {
            struct_name,
            fields,
        } => {
            let field_names = fields.iter().map(|(n, _)| *n).collect();
            st.work.push(WorkItem::FinishStructInit {
                id,
                struct_name: *struct_name,
                field_names,
            });
            for &(_, e) in fields.iter().rev() {
                st.work.push(WorkItem::Enter(e));
            }
        }
        other => enter_bind_or_meta_node(st, id, other),
    }
}

fn enter_bind_or_meta_node(st: &mut EvalState<'_>, id: UnitExprId, expr: &UnitExpr) {
    match expr {
        UnitExpr::MorphismIndex {
            key_numeric,
            key_unit,
            key_expr,
        } => push_single(
            st,
            WorkItem::FinishMorphismIndex {
                id,
                key_numeric: *key_numeric,
                key_unit: key_unit.clone(),
            },
            *key_expr,
        ),
        UnitExpr::AnnotArg {
            expected_numeric,
            expected_unit,
            arg_expr,
        } => push_single(
            st,
            WorkItem::FinishAnnotArg {
                id,
                expected_numeric: *expected_numeric,
                expected_unit: expected_unit.clone(),
            },
            *arg_expr,
        ),
        UnitExpr::Let {
            name,
            declared_units,
            declared_assumed,
            init,
            body,
        } => push_single(
            st,
            WorkItem::BindLetInit {
                id,
                name: *name,
                declared_units: declared_units.clone(),
                declared_assumed: declared_assumed.clone(),
                body: *body,
            },
            *init,
        ),
        UnitExpr::If {
            cond,
            then_br,
            else_br,
        } => {
            st.work.push(WorkItem::FinishIf(id));
            st.work.push(WorkItem::Enter(*else_br));
            st.work.push(WorkItem::Enter(*then_br));
            st.work.push(WorkItem::Enter(*cond));
        }
        UnitExpr::ReadUnits(inner) => push_single(st, WorkItem::FinishReadUnits(id), *inner),
        UnitExpr::Interpolate(inner) => push_single(st, WorkItem::FinishInterpolate(id), *inner),
        UnitExpr::Opaque { result, parts } => {
            let w = WorkItem::FinishOpaque {
                id,
                argc: parts.len(),
                result: result.clone(),
            };
            push_call_args(st, w, parts);
        }
        _ => {}
    }
}

fn push_single(st: &mut EvalState<'_>, finish: WorkItem, child: UnitExprId) {
    st.work.push(finish);
    st.work.push(WorkItem::Enter(child));
}

fn push_pair(st: &mut EvalState<'_>, finish: WorkItem, lhs: UnitExprId, rhs: UnitExprId) {
    st.work.push(finish);
    st.work.push(WorkItem::Enter(rhs));
    st.work.push(WorkItem::Enter(lhs));
}

fn push_call_args(st: &mut EvalState<'_>, finish: WorkItem, args: &[UnitExprId]) {
    st.work.push(finish);
    for &a in args.iter().rev() {
        st.work.push(WorkItem::Enter(a));
    }
}
