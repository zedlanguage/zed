//! Parsing and validation of termination & resource annotations (`@total`,
//! `@preallocated`, `@measure(e)` / `@decreases(e)`, and `@fuel(n)`).

use zed_diag::DiagDoc;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, BinOp, Decl, DeclId, Expr, ExprId, UnaryOp};

use crate::descent::{E_INVALID_FUEL, E_INVALID_MEASURE};
use crate::env::TypeEnv;

/// Validated termination and memory annotations extracted from one declaration.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct DeclTermAnnots {
    /// True when `@total` is present on this declaration or at unit level.
    pub(crate) is_total: bool,
    /// True when `@preallocated` is present on this declaration or at unit level.
    pub(crate) is_preallocated: bool,
    /// Optional explicit `@measure(e)` / `@decreases(e)` expression and span.
    pub(crate) measure: Option<(ExprId, Span)>,
    /// True when an explicit `@measure` / `@decreases` annotation was malformed.
    pub(crate) invalid_measure: bool,
    /// Optional validated compile-time positive `@fuel(n)` bound (`n >= 1`).
    pub(crate) fuel: Option<u64>,
    /// Interned `#fuelExhausted` atom symbol when `fuel.is_some()`.
    pub(crate) fuel_exhaust_atom: Option<SymId>,
    /// Span of `@fuel(n)` annotation when explicitly present.
    pub(crate) fuel_span: Option<Span>,
    /// Span of `@total` annotation when explicitly present.
    pub(crate) total_span: Option<Span>,
    /// Span of `@preallocated` annotation when explicitly present.
    pub(crate) preallocated_span: Option<Span>,
}

/// Unit-level `@total;` / `@preallocated;` defaults.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct UnitTermFlags {
    pub(crate) unit_total: Option<Span>,
    pub(crate) unit_preallocated: Option<Span>,
}

/// Scans `top_decls` for standalone unit-level `@total;` or `@preallocated;` annotations.
pub(crate) fn collect_unit_term_flags(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> UnitTermFlags {
    let mut flags = UnitTermFlags::default();
    for &decl_id in top_decls {
        if let Some(Decl::UnitAnnot(annot)) = ast.decl(decl_id) {
            match interner.resolve(annot.name) {
                Some("total") => flags.unit_total = Some(annot.span),
                Some("preallocated") => flags.unit_preallocated = Some(annot.span),
                _ => {}
            }
        }
    }
    flags
}

/// Collects and validates `@total`, `@preallocated`, `@measure`/`@decreases`, and
/// `@fuel(n)` annotations attached to `decl_id`.
pub(crate) fn extract_decl_annots(
    env: &mut TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    mut decl_id: DeclId,
    unit_flags: UnitTermFlags,
    fuel_exhaust_sym: SymId,
) -> (DeclId, DeclTermAnnots) {
    let mut out = DeclTermAnnots {
        is_total: unit_flags.unit_total.is_some(),
        is_preallocated: unit_flags.unit_preallocated.is_some(),
        total_span: unit_flags.unit_total,
        preallocated_span: unit_flags.unit_preallocated,
        ..DeclTermAnnots::default()
    };
    while let Some(Decl::Annotated { annots, decl }) = ast.decl(decl_id) {
        for annot in annots {
            apply_annot(env, ast, interner, annot, fuel_exhaust_sym, &mut out);
        }
        decl_id = *decl;
    }
    (decl_id, out)
}

fn apply_annot(
    env: &mut TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    annot: &Annot,
    fuel_exhaust_sym: SymId,
    out: &mut DeclTermAnnots,
) {
    match interner.resolve(annot.name) {
        Some("total") => {
            out.is_total = true;
            out.total_span = Some(annot.span);
        }
        Some("preallocated") => {
            out.is_preallocated = true;
            out.preallocated_span = Some(annot.span);
        }
        Some("measure" | "decreases") => parse_measure_annot(env, annot, out),
        Some("fuel") => parse_fuel_annot(env, ast, interner, annot, fuel_exhaust_sym, out),
        _ => {}
    }
}

fn parse_measure_annot(env: &mut TypeEnv, annot: &Annot, out: &mut DeclTermAnnots) {
    if annot.args.len() == 1
        && let Some(expr_id) = annot.args[0].value
    {
        out.measure = Some((expr_id, annot.span));
        return;
    }
    out.invalid_measure = true;
    env.push_diag(
        DiagDoc::error(
            E_INVALID_MEASURE,
            annot.span,
            "`@measure` requires exactly one integer measure expression",
        )
        .with_note(
            "write `@measure(n)` or `@measure(hi - lo)` with a non-negative integer measure",
        ),
    );
}

fn parse_fuel_annot(
    env: &mut TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    annot: &Annot,
    fuel_exhaust_sym: SymId,
    out: &mut DeclTermAnnots,
) {
    let Some(arg_expr) = (annot.args.len() == 1)
        .then(|| annot.args[0].value)
        .flatten()
    else {
        push_invalid_fuel(
            env,
            annot.span,
            "`@fuel(n)` requires exactly one compile-time integer argument `n >= 1`",
        );
        return;
    };
    let Some(val) = const_eval_int(ast, interner, arg_expr) else {
        push_invalid_fuel(
            env,
            annot.args[0].span,
            "`@fuel(n)` argument must be a compile-time constant integer (`n : int[1..]`), not a \
                runtime expression",
        );
        return;
    };
    if val <= Int::zero() {
        push_invalid_fuel(
            env,
            annot.args[0].span,
            format!("`@fuel({val})` must be a strictly positive integer (`n : int[1..]`)"),
        );
        return;
    }
    let Some(fuel_u64) = val.to_u64() else {
        push_invalid_fuel(
            env,
            annot.args[0].span,
            "`@fuel(n)` exceeds the 64-bit positive fuel limit",
        );
        return;
    };
    out.fuel = Some(fuel_u64);
    out.fuel_exhaust_atom = Some(fuel_exhaust_sym);
    out.fuel_span = Some(annot.span);
}

fn push_invalid_fuel(env: &mut TypeEnv, span: Span, msg: impl Into<String>) {
    env.push_diag(DiagDoc::error(E_INVALID_FUEL, span, msg).with_note(
        "supply a positive compile-time constant such as `@fuel(1000)` (exhaustion returns \
                `#fuelExhausted`)",
    ));
}

/// Strictly iterative compile-time constant integer evaluator for annotation
/// arguments and numeric guard literals (zero native recursion).
pub(crate) fn const_eval_int(ast: &AstArena, interner: &Interner, root: ExprId) -> Option<Int> {
    enum ConstOp {
        Add,
        Sub,
        Mul,
        IntDiv,
    }
    enum Step {
        Eval(ExprId),
        Neg,
        Bin(ConstOp),
    }
    let mut stack = vec![Step::Eval(root)];
    let mut vals: Vec<Int> = Vec::new();

    while let Some(step) = stack.pop() {
        match step {
            Step::Eval(eid) => match ast.expr(eid)? {
                Expr::Int(sym) => vals.push(parse_int_lexeme(interner.resolve(*sym)?)?),
                Expr::Unary {
                    op: UnaryOp::Neg,
                    operand,
                } => {
                    stack.push(Step::Neg);
                    stack.push(Step::Eval(*operand));
                }
                Expr::Binary { op, lhs, rhs } => {
                    let cop = match op {
                        BinOp::Add => ConstOp::Add,
                        BinOp::Sub => ConstOp::Sub,
                        BinOp::Mul => ConstOp::Mul,
                        BinOp::IntDiv => ConstOp::IntDiv,
                        _ => return None,
                    };
                    stack.push(Step::Bin(cop));
                    stack.push(Step::Eval(*rhs));
                    stack.push(Step::Eval(*lhs));
                }
                _ => return None,
            },
            Step::Neg => {
                let v = vals.pop()?;
                vals.push(v.neg());
            }
            Step::Bin(op) => {
                let r = vals.pop()?;
                let l = vals.pop()?;
                let res = match op {
                    ConstOp::Add => l.add(&r),
                    ConstOp::Sub => l.sub(&r),
                    ConstOp::Mul => l.mul(&r),
                    ConstOp::IntDiv => l.div_euclid(&r).ok()?,
                };
                vals.push(res);
            }
        }
    }
    (vals.len() == 1).then(|| vals.pop()).flatten()
}

/// Parses an interned Zed integer literal (decimal, `0x`, `0b`, `0o`, with `_`).
pub(crate) fn parse_int_lexeme(text: &str) -> Option<Int> {
    crate::lit::parse_int_lexeme(text, false)
}
