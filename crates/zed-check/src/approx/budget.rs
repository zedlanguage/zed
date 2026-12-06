//! Indexed `O(1)`/`O(log R)` bridge to [`crate::error_bounds`] symbolic Taylor
//! verification, with iterative expression lowering for expression-level
//! `@approx(...)`, extended `prefer:` hints, and companion-zero tolerances.

#![forbid(unsafe_code)]

use zed_domains::{Bound, CanonFloat, FloatInterval};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Rat;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, DeclId, Expr, ExprId, Param, UnaryOp};
use zed_types::{FloatDomain, TypeId, TypeNode};

use crate::effects::is_builtin_or_unresolved_callee;
use crate::env::TypedUnit;
use crate::error_bounds::{
    ApproxPrefer, ApproxSpec, BoundInterval, E_APPROX_BUDGET_EXCEEDED, E_APPROX_SINGULARITY,
    E_APPROX_UNBOUNDED_INPUT, E_FIXED_OVERFLOW, ErrorBoundRefusal, ErrorBoundReport, LoweredNode,
    LoweredNumericDag, LoweredOp, NumericCarrier, check_lowered_dag, check_unit_approx_bounds,
    refusal_to_diag,
};

use super::spec::{ToleranceValue, classify_tolerance};
use super::{ApproxAnnotSpec, ApproxPreferHint, BudgetVerdict, W_APPROX_BUDGET_UNVERIFIED};

/// Indexed cache of `check_unit_approx_bounds` results (built lazily at most once).
pub(super) struct BudgetCache {
    report: ErrorBoundReport,
    verified_by_span: FastHashMap<Span, usize>,
    refusals_by_pos: Vec<(u32, u32, usize)>,
}

impl BudgetCache {
    pub(super) fn build(
        ast: &AstArena,
        top_decls: &[DeclId],
        resolved: &ResolvedUnit,
        typed: &TypedUnit,
        interner: &Interner,
    ) -> Self {
        let report = check_unit_approx_bounds(ast, top_decls, resolved, typed, interner);
        let mut verified_by_span = FastHashMap::default();
        for (idx, site) in report.verified.iter().enumerate() {
            verified_by_span.insert(site.spec.span, idx);
        }
        let mut refusals_by_pos: Vec<(u32, u32, usize)> = report
            .refusals
            .iter()
            .enumerate()
            .map(|(idx, r)| {
                let sp = refusal_span(r);
                (sp.file.0, sp.start.0, idx)
            })
            .collect();
        refusals_by_pos.sort_unstable();
        Self {
            report,
            verified_by_span,
            refusals_by_pos,
        }
    }

    pub(super) fn lookup_verified(&self, span: Span) -> Option<Rat> {
        let &idx = self.verified_by_span.get(&span)?;
        Some(self.report.verified[idx].total_abs_error.clone())
    }

    pub(super) fn lookup_refusal(&self, owner_span: Span) -> Option<&ErrorBoundRefusal> {
        let pos = self
            .refusals_by_pos
            .partition_point(|&(f, s, _)| (f, s) < (owner_span.file.0, owner_span.start.0));
        for &(f, s, idx) in &self.refusals_by_pos[pos..] {
            if f != owner_span.file.0 || s > owner_span.end.0 {
                break;
            }
            let r = &self.report.refusals[idx];
            if refusal_span(r).end <= owner_span.end {
                return Some(r);
            }
        }
        None
    }
}

/// Converts a checked `ErrorBoundRefusal` into a verdict and optional diagnostic.
pub(super) fn classify_refusal(
    refusal: &ErrorBoundRefusal,
    diags: &mut zed_diag::DiagBag,
) -> BudgetVerdict {
    let code = match refusal {
        ErrorBoundRefusal::InvalidBudget { .. } => return BudgetVerdict::NotChecked,
        ErrorBoundRefusal::UnsupportedExpr { span, detail } => {
            diags.push(zed_diag::DiagDoc::warning(
                W_APPROX_BUDGET_UNVERIFIED,
                *span,
                format!("`@approx` budget not statically verified: {detail}"),
            ));
            return BudgetVerdict::NotChecked;
        }
        ErrorBoundRefusal::UnboundedInput { .. } => E_APPROX_UNBOUNDED_INPUT,
        ErrorBoundRefusal::Singularity { .. } => E_APPROX_SINGULARITY,
        ErrorBoundRefusal::BudgetExceeded { .. } => E_APPROX_BUDGET_EXCEEDED,
        ErrorBoundRefusal::FixedOverflow { .. } => E_FIXED_OVERFLOW,
    };
    diags.push(refusal_to_diag(refusal));
    BudgetVerdict::Refused(code)
}

/// Lowers one expression directly against its enclosing function's bounded
/// parameters and verifies it with [`check_lowered_dag`].
#[expect(
    clippy::too_many_arguments,
    reason = "single-expression symbolic Taylor fallback needs AST, resolution, types, owner params, target expr, carrier, and contract"
)]
pub(super) fn verify_expr_direct(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    owner_name: &str,
    owner_def: Option<DefId>,
    is_method: bool,
    params: &[Param],
    target: ExprId,
    carrier: NumericCarrier,
    spec: &ApproxAnnotSpec,
    diags: &mut zed_diag::DiagBag,
) -> BudgetVerdict {
    let param_tys: &[TypeId] = if params.is_empty() && !is_method {
        &[]
    } else if let Some(TypeNode::Fn {
        params: param_tys, ..
    }) = owner_def
        .and_then(|d| typed.def_type(d))
        .and_then(|t| typed.arena.get(t))
    {
        param_tys
    } else {
        return BudgetVerdict::NotChecked;
    };
    let eb_spec = ApproxSpec {
        abs_err: spec.abs_err.clone(),
        rel_err: spec.rel_err.clone(),
        prefer: match spec.prefer {
            Some(ApproxPreferHint::Fixed) => ApproxPrefer::Fixed,
            Some(ApproxPreferHint::Fast) => ApproxPrefer::Fast,
            _ => ApproxPrefer::Default,
        },
        strategy: None,
        span: spec.span,
    };
    let dag = match lower_expr_dag(
        ast, resolved, typed, interner, owner_name, is_method, params, param_tys, target, carrier,
        spec.span,
    ) {
        Ok(d) => d,
        Err(refusal) => return classify_refusal(&refusal, diags),
    };
    match check_lowered_dag(dag, carrier, eb_spec) {
        Ok(site) => BudgetVerdict::Verified {
            total_abs_error: site.total_abs_error,
        },
        Err(refusal) => classify_refusal(&refusal, diags),
    }
}

enum Step {
    Eval(ExprId),
    Un(UnaryOp),
    Bin(BinOp),
    Call(&'static str, usize),
}

struct LowerCtx<'a> {
    ast: &'a AstArena,
    resolved: &'a ResolvedUnit,
    typed: &'a TypedUnit,
    interner: &'a Interner,
    carrier: NumericCarrier,
    params: FastHashMap<SymId, (usize, TypeId, Span)>,
    recv_ty: Option<TypeId>,
    next_idx: usize,
    env: FastHashMap<SymId, u32>,
    this_node: Option<u32>,
    nodes: Vec<LoweredNode>,
    stack: Vec<Step>,
    vals: Vec<u32>,
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative DAG lowerer seeds bounded params (offsetting method receivers) and lowers one pure arithmetic subtree"
)]
fn lower_expr_dag(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    name: &str,
    is_method: bool,
    params: &[Param],
    param_tys: &[TypeId],
    root: ExprId,
    carrier: NumericCarrier,
    span: Span,
) -> Result<LoweredNumericDag, ErrorBoundRefusal> {
    let (recv_ty, rest_tys, offset) = if is_method {
        (
            param_tys.first().copied(),
            param_tys.get(1..).unwrap_or(&[]),
            1usize,
        )
    } else {
        (None, param_tys, 0usize)
    };
    let mut param_map: FastHashMap<SymId, (usize, TypeId, Span)> = FastHashMap::default();
    for (idx, (p, &tid)) in params.iter().zip(rest_tys.iter()).enumerate() {
        param_map.insert(p.name, (idx + offset, tid, p.span));
    }
    let mut ctx = LowerCtx {
        ast,
        resolved,
        typed,
        interner,
        carrier,
        params: param_map,
        recv_ty,
        next_idx: params.len() + offset,
        env: FastHashMap::default(),
        this_node: None,
        nodes: Vec::new(),
        stack: vec![Step::Eval(root)],
        vals: Vec::new(),
    };
    while let Some(step) = ctx.stack.pop() {
        match step {
            Step::Eval(eid) => ctx.eval(eid)?,
            Step::Un(UnaryOp::Neg) => {
                let a = ctx.vals.pop().unwrap_or_default();
                let id = push_node(&mut ctx.nodes, LoweredOp::Neg(a), carrier);
                ctx.vals.push(id);
            }
            Step::Un(UnaryOp::Not) => return Err(unsupported(span, "boolean negation")),
            Step::Bin(op) => {
                let b = ctx.vals.pop().unwrap_or_default();
                let a = ctx.vals.pop().unwrap_or_default();
                let lop = match op {
                    BinOp::Add => LoweredOp::Add(a, b),
                    BinOp::Sub => LoweredOp::Sub(a, b),
                    BinOp::Mul => LoweredOp::Mul(a, b),
                    BinOp::Div => LoweredOp::Div(a, b),
                    _ => return Err(unsupported(span, "unsupported binary op")),
                };
                let id = push_node(&mut ctx.nodes, lop, carrier);
                ctx.vals.push(id);
            }
            Step::Call(cname, arity) => {
                let lop = finish_call(cname, arity, &mut ctx.vals, span)?;
                let id = push_node(&mut ctx.nodes, lop, carrier);
                ctx.vals.push(id);
            }
        }
    }
    Ok(LoweredNumericDag {
        name: name.to_owned(),
        span,
        nodes: ctx.nodes,
    })
}

impl LowerCtx<'_> {
    fn eval(&mut self, eid: ExprId) -> Result<(), ErrorBoundRefusal> {
        let sp = self.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
        let Some(expr) = self.ast.expr(eid) else {
            return Err(unsupported(sp, "missing expression node"));
        };
        match expr {
            Expr::Int(_) | Expr::Float(_) | Expr::Rat(_) => {
                match classify_tolerance(self.ast, self.interner, eid) {
                    ToleranceValue::Finite(r) => {
                        let id =
                            push_node(&mut self.nodes, LoweredOp::Const(r), NumericCarrier::Exact);
                        self.vals.push(id);
                        Ok(())
                    }
                    _ => Err(unsupported(sp, "non-finite constant")),
                }
            }
            Expr::This => self.lower_input(eid, None, sp),
            Expr::Name(sym) => self.lower_input(eid, Some(*sym), sp),
            Expr::Unary { op, operand } => {
                self.stack.push(Step::Un(*op));
                self.stack.push(Step::Eval(*operand));
                Ok(())
            }
            Expr::Binary { op, lhs, rhs } => {
                self.stack.push(Step::Bin(*op));
                self.stack.push(Step::Eval(*rhs));
                self.stack.push(Step::Eval(*lhs));
                Ok(())
            }
            Expr::Call { callee, args } => self.lower_call(*callee, args, sp),
            _ => Err(unsupported(sp, "non-arithmetic expression form")),
        }
    }

    fn lower_input(
        &mut self,
        eid: ExprId,
        sym: Option<SymId>,
        sp: Span,
    ) -> Result<(), ErrorBoundRefusal> {
        if let Some(cached) = sym.map_or(self.this_node, |s| self.env.get(&s).copied()) {
            self.vals.push(cached);
            return Ok(());
        }
        let (idx, tid, pname, psp) = match sym {
            None => (
                0usize,
                self.recv_ty
                    .ok_or_else(|| unsupported(sp, "receiver outside method"))?,
                "this",
                sp,
            ),
            Some(s) => {
                if let Some(&(idx, tid, psp)) = self.params.get(&s) {
                    (idx, tid, self.interner.resolve(s).unwrap_or("param"), psp)
                } else if let Some(Resolution::Single(d)) = self.resolved.expr_resolution(eid)
                    && let Some(tid) = self.typed.def_type(*d)
                {
                    let idx = self.next_idx;
                    self.next_idx += 1;
                    (idx, tid, self.interner.resolve(s).unwrap_or("var"), sp)
                } else {
                    return Err(unsupported(sp, "non-parameter reference"));
                }
            }
        };
        let domain = param_bound(self.typed, tid, pname, psp)?;
        let op = LoweredOp::Input {
            index: u32::try_from(idx).unwrap_or(u32::MAX),
            name: pname.to_owned(),
            domain,
        };
        let id = push_node(&mut self.nodes, op, self.carrier);
        match sym {
            None => self.this_node = Some(id),
            Some(s) => {
                self.env.insert(s, id);
            }
        }
        self.vals.push(id);
        Ok(())
    }

    fn lower_call(
        &mut self,
        callee: ExprId,
        args: &[zed_syntax::ast::CallArg],
        sp: Span,
    ) -> Result<(), ErrorBoundRefusal> {
        let Some(Expr::Name(s)) = self.ast.expr(callee) else {
            return Err(unsupported(sp, "indirect call"));
        };
        if !is_builtin_or_unresolved_callee(self.resolved, callee) {
            return Err(unsupported(sp, "user function call"));
        }
        let Some(cname) = self.interner.resolve(*s).and_then(supported_builtin) else {
            return Err(unsupported(sp, "unsupported builtin call"));
        };
        self.stack.push(Step::Call(cname, args.len()));
        for a in args.iter().rev() {
            let Some(v) = a.value else {
                return Err(unsupported(a.span, "punned call argument"));
            };
            self.stack.push(Step::Eval(v));
        }
        Ok(())
    }
}

fn supported_builtin(name: &str) -> Option<&'static str> {
    Some(match name {
        "abs" => "abs",
        "sqrt" => "sqrt",
        "exp" => "exp",
        "log" => "log",
        "sin" => "sin",
        "cos" => "cos",
        "fma" => "fma",
        _ => return None,
    })
}

fn finish_call(
    cname: &str,
    arity: usize,
    vals: &mut Vec<u32>,
    span: Span,
) -> Result<LoweredOp, ErrorBoundRefusal> {
    if cname == "fma" {
        if arity != 3 {
            return Err(unsupported(span, "fma requires 3 arguments"));
        }
        let c = vals.pop().unwrap_or_default();
        let b = vals.pop().unwrap_or_default();
        let a = vals.pop().unwrap_or_default();
        return Ok(LoweredOp::Fma(a, b, c));
    }
    if arity != 1 {
        return Err(unsupported(span, "unary math call arity mismatch"));
    }
    let a = vals.pop().unwrap_or_default();
    Ok(match cname {
        "abs" => LoweredOp::Abs(a),
        "sqrt" => LoweredOp::Sqrt(a),
        "exp" => LoweredOp::Exp(a),
        "log" => LoweredOp::Log(a),
        "sin" => LoweredOp::Sin(a),
        _ => LoweredOp::Cos(a),
    })
}

fn param_bound(
    typed: &TypedUnit,
    tid: TypeId,
    name: &str,
    span: Span,
) -> Result<BoundInterval, ErrorBoundRefusal> {
    match typed.arena.get(tid) {
        Some(TypeNode::Float(FloatDomain::F16(iv))) => float_bound(*iv, name, span),
        Some(TypeNode::Float(FloatDomain::Bf16(iv))) => float_bound(*iv, name, span),
        Some(TypeNode::Float(FloatDomain::F32(iv))) => float_bound(*iv, name, span),
        Some(TypeNode::Float(FloatDomain::F64(iv))) => float_bound(*iv, name, span),
        Some(TypeNode::Int(id)) => match (id.interval().lo(), id.interval().hi()) {
            (Some(Bound::Finite(lo)), Some(Bound::Finite(hi))) if lo <= hi => Ok(BoundInterval {
                lo: Rat::from_int(lo.clone()),
                hi: Rat::from_int(hi.clone()),
            }),
            _ => Err(unbounded(span, name)),
        },
        _ => Err(unbounded(span, name)),
    }
}

fn float_bound<F: CanonFloat>(
    iv: FloatInterval<F>,
    name: &str,
    span: Span,
) -> Result<BoundInterval, ErrorBoundRefusal> {
    let Some((lo, hi)) = iv.bounds() else {
        return Err(unbounded(span, name));
    };
    if iv.may_nan() || lo.is_infinite() || hi.is_infinite() {
        return Err(unbounded(span, name));
    }
    let (Ok(lo_r), Ok(hi_r)) = (Rat::from_f64(lo.to_f64()), Rat::from_f64(hi.to_f64())) else {
        return Err(unbounded(span, name));
    };
    if lo_r <= hi_r {
        Ok(BoundInterval { lo: lo_r, hi: hi_r })
    } else {
        Err(unbounded(span, name))
    }
}

fn unbounded(span: Span, name: &str) -> ErrorBoundRefusal {
    ErrorBoundRefusal::UnboundedInput {
        span,
        param: name.to_owned(),
    }
}

fn push_node(nodes: &mut Vec<LoweredNode>, op: LoweredOp, carrier: NumericCarrier) -> u32 {
    let id = u32::try_from(nodes.len()).unwrap_or(u32::MAX);
    nodes.push(LoweredNode { op, carrier });
    id
}

fn unsupported(span: Span, detail: &str) -> ErrorBoundRefusal {
    ErrorBoundRefusal::UnsupportedExpr {
        span,
        detail: detail.to_owned(),
    }
}

pub(super) fn refusal_span(r: &ErrorBoundRefusal) -> Span {
    match r {
        ErrorBoundRefusal::InvalidBudget { span, .. }
        | ErrorBoundRefusal::UnboundedInput { span, .. }
        | ErrorBoundRefusal::UnsupportedExpr { span, .. }
        | ErrorBoundRefusal::Singularity { span, .. }
        | ErrorBoundRefusal::BudgetExceeded { span, .. }
        | ErrorBoundRefusal::FixedOverflow { span, .. } => *span,
    }
}
