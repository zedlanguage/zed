//! Iterative parser helpers extracting flat axis permutations, hierarchical
//! `(Shape, Stride)` descriptors, and `swizzle(bits, base, shift[, width])` specs
//! from surface `with layout(...)` AST arguments (`R6-02a/layout-facet`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId, UnaryOp};
use zed_zir::layout::{LayoutDim, LayoutMode, LayoutSwizzle, SwizzleSpec, ZirLayout};

use crate::lit::parse_int_lexeme;

use super::facet_check::map_layout_err;
use super::{E_LAYOUT_INVALID_AXIS, E_LAYOUT_INVALID_SPEC, E_LAYOUT_INVALID_SWIZZLE};

/// Parsed surface syntax form of `with layout(...)`.
pub(super) enum ParsedLayoutArgs {
    /// Flat axis permutation `layout(n, h, w, c)` with optional trailing `swizzle(...)`.
    AxisOrder {
        axes: Vec<SymId>,
        swizzle: Option<LayoutSwizzle>,
    },
    /// Hierarchical `(Shape, Stride)` descriptor `layout(((2, 4), (4, 1)))` + optional `swizzle(...)`.
    Hierarchical { layout: ZirLayout },
    /// Standalone `layout(swizzle(bits, base, shift[, width]))` over default row-major shape.
    SwizzleOnly { swizzle: LayoutSwizzle },
}

/// Parses the argument list of a surface `with layout(...)` facet cleanly.
pub(super) fn parse_layout_facet_args(
    ast: &AstArena,
    args: &[CallArg],
    interner: &Interner,
    span: Span,
) -> Result<ParsedLayoutArgs, Box<DiagDoc>> {
    if args.is_empty() {
        return Err(Box::new(DiagDoc::error(
            E_LAYOUT_INVALID_SPEC,
            span,
            "`with layout(...)` requires axis names, a `(Shape, Stride)` pair, or `swizzle(...)`",
        )));
    }
    let mut axes: Vec<SymId> = Vec::new();
    let mut swizzle: Option<LayoutSwizzle> = None;
    let mut hier_pair: Option<(ExprId, ExprId)> = None;
    for arg in args {
        classify_layout_arg(
            ast,
            arg,
            interner,
            span,
            &mut axes,
            &mut swizzle,
            &mut hier_pair,
        )?;
    }
    finalize_layout_args(ast, axes, swizzle, hier_pair, interner, span)
}

fn classify_layout_arg(
    ast: &AstArena,
    arg: &CallArg,
    interner: &Interner,
    span: Span,
    axes: &mut Vec<SymId>,
    swizzle: &mut Option<LayoutSwizzle>,
    hier_pair: &mut Option<(ExprId, ExprId)>,
) -> Result<(), Box<DiagDoc>> {
    let Some(eid) = arg.value else {
        return Err(Box::new(DiagDoc::error(
            E_LAYOUT_INVALID_SPEC,
            span,
            "`with layout(...)` does not accept missing argument values",
        )));
    };
    let Some(expr) = ast.expr(eid) else {
        return Err(Box::new(DiagDoc::error(
            E_LAYOUT_INVALID_SPEC,
            span,
            "malformed expression inside `with layout(...)`",
        )));
    };
    match expr {
        Expr::Name(sym) => axes.push(*sym),
        Expr::Call {
            callee,
            args: call_args,
        } => {
            let sw = parse_swizzle_call(ast, *callee, call_args, interner, span)?;
            if swizzle.is_some() {
                return Err(Box::new(DiagDoc::error(
                    E_LAYOUT_INVALID_SWIZZLE,
                    span,
                    "duplicate `swizzle(...)` inside `with layout(...)`",
                )));
            }
            *swizzle = Some(sw);
        }
        Expr::Tuple(elems) if elems.len() == 2 => {
            if hier_pair.is_some() {
                return Err(Box::new(DiagDoc::error(
                    E_LAYOUT_INVALID_SPEC,
                    span,
                    "multiple hierarchical `(Shape, Stride)` pairs in `with layout(...)`",
                )));
            }
            *hier_pair = Some((elems[0], elems[1]));
        }
        _ => {
            return Err(Box::new(DiagDoc::error(
                E_LAYOUT_INVALID_AXIS,
                span,
                "expected axis identifier, `(Shape, Stride)` tuple, or `swizzle(...)` in `layout(...)`",
            )));
        }
    }
    Ok(())
}

fn finalize_layout_args(
    ast: &AstArena,
    axes: Vec<SymId>,
    swizzle: Option<LayoutSwizzle>,
    hier_pair: Option<(ExprId, ExprId)>,
    interner: &Interner,
    span: Span,
) -> Result<ParsedLayoutArgs, Box<DiagDoc>> {
    if let Some((shape_e, stride_e)) = hier_pair {
        if !axes.is_empty() {
            return Err(Box::new(DiagDoc::error(
                E_LAYOUT_INVALID_SPEC,
                span,
                "cannot mix flat axis names with a hierarchical `(Shape, Stride)` descriptor",
            )));
        }
        let mode = parse_hier_mode_iter(ast, shape_e, stride_e, interner, span)?;
        let mut layout = ZirLayout::new(mode);
        if let Some(sw) = swizzle {
            layout = layout.with_swizzle(sw);
        }
        return Ok(ParsedLayoutArgs::Hierarchical { layout });
    }
    if axes.is_empty()
        && let Some(sw) = swizzle
    {
        return Ok(ParsedLayoutArgs::SwizzleOnly { swizzle: sw });
    }
    Ok(ParsedLayoutArgs::AxisOrder { axes, swizzle })
}

fn parse_swizzle_call(
    ast: &AstArena,
    callee: ExprId,
    args: &[CallArg],
    interner: &Interner,
    span: Span,
) -> Result<LayoutSwizzle, Box<DiagDoc>> {
    let Some(Expr::Name(sym)) = ast.expr(callee) else {
        return Err(Box::new(DiagDoc::error(
            E_LAYOUT_INVALID_SWIZZLE,
            span,
            "expected `swizzle(bits, base, shift[, width])` inside `with layout(...)`",
        )));
    };
    if interner.resolve(*sym).unwrap_or("") != "swizzle" {
        return Err(Box::new(DiagDoc::error(
            E_LAYOUT_INVALID_SPEC,
            span,
            format!(
                "unsupported layout combinator call `{}` inside `with layout(...)`",
                interner.resolve(*sym).unwrap_or("?")
            ),
        )));
    }
    if args.len() != 3 && args.len() != 4 {
        return Err(Box::new(DiagDoc::error(
            E_LAYOUT_INVALID_SWIZZLE,
            span,
            format!(
                "`swizzle(...)` expects 3 or 4 integer arguments (bits, base, shift[, width]), found `{}`",
                args.len()
            ),
        )));
    }
    let mut nums = [0u8; 4];
    for (i, a) in args.iter().enumerate() {
        let val = a
            .value
            .and_then(|eid| eval_const_int_iter(ast, eid, interner))
            .and_then(|v| v.to_i64())
            .and_then(|v| u8::try_from(v).ok())
            .ok_or_else(|| {
                Box::new(DiagDoc::error(
                    E_LAYOUT_INVALID_SWIZZLE,
                    span,
                    format!("`swizzle` argument {i} must be a non-negative integer in 0..=255"),
                ))
            })?;
        nums[i] = val;
    }
    let (bits, base, shift) = (nums[0], nums[1], nums[2]);
    let width = if args.len() == 4 {
        nums[3]
    } else {
        base.saturating_add(shift).saturating_add(bits)
    };
    let spec = map_layout_err(SwizzleSpec::new(bits, base, shift, width), span)?;
    map_layout_err(LayoutSwizzle::from_spec(spec), span)
}

/// Strictly iterative paired-tuple `(Shape, Stride)` tree parser (zero native recursion).
fn parse_hier_mode_iter(
    ast: &AstArena,
    shape_root: ExprId,
    stride_root: ExprId,
    interner: &Interner,
    span: Span,
) -> Result<LayoutMode, Box<DiagDoc>> {
    enum Step {
        Pair(ExprId, ExprId),
        BuildTuple(usize),
    }
    let mut work = vec![Step::Pair(shape_root, stride_root)];
    let mut built: Vec<LayoutMode> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Pair(se, de) => match (ast.expr(se), ast.expr(de)) {
                (Some(Expr::Tuple(ss)), Some(Expr::Tuple(ds))) => {
                    if ss.len() != ds.len() || ss.is_empty() {
                        return Err(Box::new(DiagDoc::error(
                            E_LAYOUT_INVALID_SPEC,
                            span,
                            "hierarchical `(Shape, Stride)` tuples must be non-empty and match in arity",
                        )));
                    }
                    work.push(Step::BuildTuple(ss.len()));
                    for (&s_child, &d_child) in ss.iter().zip(ds).rev() {
                        work.push(Step::Pair(s_child, d_child));
                    }
                }
                _ => {
                    let s_val = eval_const_int_iter(ast, se, interner).ok_or_else(|| {
                        Box::new(DiagDoc::error(
                            E_LAYOUT_INVALID_SPEC,
                            span,
                            "hierarchical layout shape leaf must be an integer literal",
                        ))
                    })?;
                    let d_val = eval_const_int_iter(ast, de, interner).ok_or_else(|| {
                        Box::new(DiagDoc::error(
                            E_LAYOUT_INVALID_SPEC,
                            span,
                            "hierarchical layout stride leaf must be an integer literal",
                        ))
                    })?;
                    let s_dim = map_layout_err(LayoutDim::static_nonneg(s_val), span)?;
                    let d_dim = map_layout_err(LayoutDim::static_nonneg(d_val), span)?;
                    built.push(LayoutMode::leaf(s_dim, d_dim));
                }
            },
            Step::BuildTuple(count) => {
                let start = built.len().saturating_sub(count);
                let children = built.split_off(start);
                built.push(LayoutMode::tuple(children));
            }
        }
    }
    match built.pop() {
        Some(mode) => Ok(mode),
        None => Err(Box::new(DiagDoc::error(
            E_LAYOUT_INVALID_SPEC,
            span,
            "empty hierarchical `(Shape, Stride)` layout",
        ))),
    }
}

fn eval_const_int_iter(ast: &AstArena, mut eid: ExprId, interner: &Interner) -> Option<Int> {
    let mut neg = false;
    while let Some(Expr::Unary {
        op: UnaryOp::Neg,
        operand,
    }) = ast.expr(eid)
    {
        neg = !neg;
        eid = *operand;
    }
    let Expr::Int(sym) = ast.expr(eid)? else {
        return None;
    };
    let val = parse_int_lexeme(interner.resolve(*sym)?, false)?;
    Some(if neg { val.neg() } else { val })
}
