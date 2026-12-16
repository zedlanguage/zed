//! Iterative lowering of surface `[T; d1, ..., dk]` (`ShapeDim`) into
//! validated [`TensorShape`] descriptors and nested exact morphism [`TypeId`]s
//! (`int[0..<d1] -> ... -> int[0..<dk] -> T`, `design/04-05 §8.4`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::shapes::{
    NonLinearSize, ShapeAxis, ShapeUnifier, SizeExpr, SizeVarId, TensorShape,
};
use zed_domains::{Bound, Interval};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, ShapeDim, TypeId as AstTypeId, UnaryOp};
use zed_types::{TypeArena, TypeId};

use crate::env::TypeEnv;
use crate::lit::parse_int_lexeme;

use super::E_TENSOR_INVALID_DIM;

/// Scoped symbol-to-[`SizeVarId`] mapping shared across a declaration or signature
/// so repeated size variables (e.g. `n` in `[f64; m, n]` and `[f64; n, k]`) map
/// to the exact same [`SizeVarId`].
#[derive(Clone, Debug, Default)]
pub struct SizeVarScope {
    by_sym: FastHashMap<SymId, SizeVarId>,
}

impl SizeVarScope {
    /// Creates an empty size-variable scope.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Looks up or allocates the [`SizeVarId`] bound to `sym`.
    pub fn get_or_intern(&mut self, sym: SymId, unifier: &mut ShapeUnifier) -> SizeVarId {
        if let Some(&v) = self.by_sym.get(&sym) {
            return v;
        }
        let v = unifier.fresh_var();
        self.by_sym.insert(sym, v);
        v
    }

    /// Looks up an already-bound [`SizeVarId`] without mutating the scope.
    #[must_use]
    pub fn lookup(&self, sym: SymId) -> Option<SizeVarId> {
        self.by_sym.get(&sym).copied()
    }
}

/// Combined output of lowering surface `[T; d1, ..., dk]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoweredTensorType {
    /// Desugared nested exact morphism type `int[0..<d1] -> ... -> int[0..<dk] -> T`.
    pub type_id: TypeId,
    /// Structured dependent shape preserving level names, wildcards, and affine/nonlinear extents.
    pub shape: TensorShape,
}

/// Lowers a sized AST array type `[T; d1, ..., dk]` inside `ty_lower.rs`,
/// recording any [`E_TENSOR_INVALID_DIM`] diagnostics into `env` and returning
/// the nested exact morphism `TypeId` (`int[0..<d1] -> ... -> int[0..<dk] -> T`).
pub fn lower_sized_array_type(
    env: &mut TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    tid: AstTypeId,
    elem_ty: TypeId,
) -> TypeId {
    let Some(dims) = ast.array_type_dims(tid) else {
        return env.arena.array(elem_ty);
    };
    let mut unifier = ShapeUnifier::new();
    let mut scope = SizeVarScope::new();
    match lower_shape_dims(dims, ast, interner, &mut unifier, &mut scope) {
        Ok(shape) => shape_to_morphism_type_id(&mut env.arena, &shape, elem_ty),
        Err(diags) => {
            for d in diags {
                env.push_diag(d);
            }
            env.arena.never
        }
    }
}

/// Lowers a slice of parsed [`ShapeDim`] descriptors into a validated [`TensorShape`].
pub fn lower_shape_dims(
    dims: &[ShapeDim],
    ast: &AstArena,
    interner: &Interner,
    unifier: &mut ShapeUnifier,
    scope: &mut SizeVarScope,
) -> Result<TensorShape, Vec<DiagDoc>> {
    let mut axes = Vec::with_capacity(dims.len());
    let mut diags = Vec::new();
    for (idx, dim) in dims.iter().enumerate() {
        let extent = match dim.extent {
            None => SizeExpr::wildcard(unifier.fresh_var()),
            Some(eid) => match lower_shape_dim_expr(idx, eid, ast, interner, unifier, scope) {
                Ok(ex) => ex,
                Err(d) => {
                    diags.push(*d);
                    continue;
                }
            },
        };
        if let Some(c) = extent.as_const()
            && c.is_negative()
        {
            diags.push(DiagDoc::error(
                E_TENSOR_INVALID_DIM,
                dim.span,
                format!(
                    "tensor axis {idx} has negative extent `{c}` (extents must satisfy `int[0..]`)"
                ),
            ));
            continue;
        }
        axes.push(ShapeAxis {
            name: dim.name,
            extent,
        });
    }
    if !diags.is_empty() {
        return Err(diags);
    }
    Ok(TensorShape { axes })
}

/// Desugars a validated [`TensorShape`] and leaf element `elem_ty` into nested
/// exact total morphisms `int[0..<d1] -> ... -> int[0..<dk] -> elem_ty` (`§8.4`).
///
/// Exact morphism domains have `guarantee == permission == key` and are invariant
/// under semantic subtyping.
pub fn shape_to_morphism_type_id(
    arena: &mut TypeArena,
    shape: &TensorShape,
    elem_ty: TypeId,
) -> TypeId {
    let mut cur = elem_ty;
    for axis in shape.axes.iter().rev() {
        let (guarantee, permission) = axis_domain_bounds(arena, &axis.extent);
        cur = arena.bounded_morphism(guarantee, permission, cur, true);
    }
    cur
}

fn axis_domain_bounds(arena: &mut TypeArena, extent: &SizeExpr) -> (TypeId, TypeId) {
    match extent.as_const() {
        Some(c) if c.is_zero() => (arena.never, arena.never),
        Some(c) if !c.is_negative() => {
            let hi = c.sub(&Int::one());
            let dom = arena.int_interval(Interval::closed(
                Bound::Finite(Int::zero()),
                Bound::Finite(hi),
            ));
            (dom, dom)
        }
        _ => (
            arena.never,
            arena.int_interval(Interval::at_least(Int::zero())),
        ),
    }
}

enum DimStep {
    Enter(ExprId),
    FinishUnary(UnaryOp, Span),
    FinishBinary(BinOp, Span),
}

/// Iteratively lowers a surface AST dimension expression (`ExprId`) into a
/// canonical [`SizeExpr`] with zero native recursion (`O(|expr|)`).
pub fn lower_shape_dim_expr(
    axis: usize,
    root: ExprId,
    ast: &AstArena,
    interner: &Interner,
    unifier: &mut ShapeUnifier,
    scope: &mut SizeVarScope,
) -> Result<SizeExpr, Box<DiagDoc>> {
    let mut work = vec![DimStep::Enter(root)];
    let mut vals: Vec<SizeExpr> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            DimStep::Enter(eid) => {
                enter_dim_expr(
                    axis, eid, ast, interner, unifier, scope, &mut work, &mut vals,
                )?;
            }
            DimStep::FinishUnary(op, span) => {
                let operand = pop_size(&mut vals);
                vals.push(eval_dim_unary(axis, op, &operand, span)?);
            }
            DimStep::FinishBinary(op, span) => {
                let rhs = pop_size(&mut vals);
                let lhs = pop_size(&mut vals);
                vals.push(eval_dim_binary(axis, op, &lhs, &rhs, span)?);
            }
        }
    }
    Ok(pop_size(&mut vals))
}

fn pop_size(vals: &mut Vec<SizeExpr>) -> SizeExpr {
    match vals.pop() {
        Some(s) => s,
        None => SizeExpr::from_usize(0),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative AST dimension lowerer carries axis index, arena, interner, unifier, scope, and stacks"
)]
fn enter_dim_expr(
    axis: usize,
    eid: ExprId,
    ast: &AstArena,
    interner: &Interner,
    unifier: &mut ShapeUnifier,
    scope: &mut SizeVarScope,
    work: &mut Vec<DimStep>,
    vals: &mut Vec<SizeExpr>,
) -> Result<(), Box<DiagDoc>> {
    let span = ast.expr_span(eid).unwrap_or(Span::synthetic());
    let Some(expr) = ast.expr(eid) else {
        return Err(Box::new(DiagDoc::error(
            E_TENSOR_INVALID_DIM,
            span,
            format!("missing dimension expression on tensor axis {axis}"),
        )));
    };
    match expr {
        Expr::Int(sym) => {
            let raw = interner.resolve(*sym).unwrap_or("");
            let Some(val) = parse_int_lexeme(raw, false) else {
                return Err(Box::new(DiagDoc::error(
                    E_TENSOR_INVALID_DIM,
                    span,
                    format!("invalid integer literal `{raw}` on tensor axis {axis}"),
                )));
            };
            vals.push(SizeExpr::Affine(zed_domains::shapes::AffineSize::constant(
                val,
            )));
            Ok(())
        }
        Expr::Name(sym) => {
            let v = scope.get_or_intern(*sym, unifier);
            vals.push(SizeExpr::var(v));
            Ok(())
        }
        Expr::Unary { op, operand } => {
            work.push(DimStep::FinishUnary(*op, span));
            work.push(DimStep::Enter(*operand));
            Ok(())
        }
        Expr::Binary { op, lhs, rhs } => {
            work.push(DimStep::FinishBinary(*op, span));
            work.push(DimStep::Enter(*rhs));
            work.push(DimStep::Enter(*lhs));
            Ok(())
        }
        _ => Err(Box::new(DiagDoc::error(
            E_TENSOR_INVALID_DIM,
            span,
            format!(
                "tensor axis {axis} extent must be a non-negative integer expression, size variable, or `_`"
            ),
        ))),
    }
}

fn eval_dim_unary(
    axis: usize,
    op: UnaryOp,
    operand: &SizeExpr,
    span: Span,
) -> Result<SizeExpr, Box<DiagDoc>> {
    match op {
        UnaryOp::Neg => match operand.to_affine() {
            Some(a) => Ok(SizeExpr::Affine(a.neg())),
            None => Ok(SizeExpr::Affine(zed_domains::shapes::AffineSize::zero()).sub_expr(operand)),
        },
        UnaryOp::Not => Err(Box::new(DiagDoc::error(
            E_TENSOR_INVALID_DIM,
            span,
            format!("boolean unary `!` is not valid in tensor axis {axis} extent"),
        ))),
    }
}

fn eval_dim_binary(
    axis: usize,
    op: BinOp,
    lhs: &SizeExpr,
    rhs: &SizeExpr,
    span: Span,
) -> Result<SizeExpr, Box<DiagDoc>> {
    match op {
        BinOp::Add => Ok(lhs.add_expr(rhs)),
        BinOp::Sub => Ok(lhs.sub_expr(rhs)),
        BinOp::Mul => Ok(lhs.mul_expr(rhs)),
        BinOp::IntDiv => {
            if let (Some(a), Some(b)) = (lhs.as_const(), rhs.as_const()) {
                if b.is_zero() {
                    return Err(Box::new(DiagDoc::error(
                        E_TENSOR_INVALID_DIM,
                        span,
                        format!("division by zero in tensor axis {axis} extent"),
                    )));
                }
                let q = a.div_floor(b).unwrap_or_default();
                return Ok(SizeExpr::Affine(zed_domains::shapes::AffineSize::constant(
                    q,
                )));
            }
            Ok(SizeExpr::NonLinear(NonLinearSize::IntDiv {
                num: Box::new(lhs.clone()),
                den: Box::new(rhs.clone()),
            }))
        }
        BinOp::Pow => {
            if let (Some(a), Some(b)) = (lhs.as_const(), rhs.as_const())
                && !b.is_negative()
                && let Some(exp_u32) = b.to_i64().and_then(|v| u32::try_from(v).ok())
                && exp_u32 <= 64
                && a.bit_len().saturating_mul(u64::from(exp_u32)) <= 4096
            {
                return Ok(SizeExpr::Affine(zed_domains::shapes::AffineSize::constant(
                    a.pow(exp_u32),
                )));
            }
            Ok(SizeExpr::NonLinear(NonLinearSize::Pow {
                base: Box::new(lhs.clone()),
                exp: Box::new(rhs.clone()),
            }))
        }
        _ => Err(Box::new(DiagDoc::error(
            E_TENSOR_INVALID_DIM,
            span,
            format!(
                "operator `{}` is not valid in integer tensor axis {axis} extent",
                op.as_str()
            ),
        ))),
    }
}
