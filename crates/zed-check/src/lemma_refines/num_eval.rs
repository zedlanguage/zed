//! Strictly iterative numeric AST evaluator for pure arithmetic/math expressions
//! used by relational `@refines(spec_fn, by: eps)` oracle certification.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{AstArena, BinOp, BindTarget, Expr, ExprId, Stmt, UnaryOp};

use crate::lit::parse_int_lexeme;
use zed_diag::DiagDoc;
use zed_syntax::ast::{Param, Type};

use crate::approx::{
    ApproxAnnotSpec, ApproxOracleVerdict, ApproxPreferHint, OracleValue, check_approx_oracle,
};

use super::{CheckedRefinesSite, E_REFINES_BOUND_VIOLATED, LemmaRefinesReport, RefinesSpec};

/// Canonical `f64` sample grid covering negative, zero, sub-unit, and unit points.
const F64_SAMPLES: [f64; 7] = [-1.0, -0.5, -0.25, 0.0, 0.25, 0.5, 1.0];
/// Maximum sample combinations evaluated per `@refines` site (bounded `O(1)`).
const MAX_SAMPLE_POINTS: usize = 64;

enum EvalStep {
    Eval(ExprId),
    Unary(UnaryOp),
    Binary(BinOp),
    Call(SymId, usize),
    Bind(SymId),
    PopEnv(SymId, Option<f64>),
    IfBranch {
        then_e: ExprId,
        else_e: Option<ExprId>,
    },
}

fn step_eval_expr(
    ast: &AstArena,
    eid: ExprId,
    local_env: &FastHashMap<SymId, f64>,
    interner: &Interner,
    work: &mut Vec<EvalStep>,
    vals: &mut Vec<f64>,
) -> Option<()> {
    match ast.expr(eid)? {
        Expr::Int(sym) => {
            let iv = parse_int_lexeme(interner.resolve(*sym)?, false)?;
            vals.push(iv.to_string().parse::<f64>().ok()?);
        }
        Expr::Float(sym) => {
            let s = interner.resolve(*sym)?;
            vals.push(s.replace('_', "").parse::<f64>().ok()?);
        }
        Expr::Name(sym) => vals.push(*local_env.get(sym)?),
        Expr::Annotated { expr: inner, .. } => work.push(EvalStep::Eval(*inner)),
        Expr::Unary { op, operand } => {
            work.push(EvalStep::Unary(*op));
            work.push(EvalStep::Eval(*operand));
        }
        Expr::Binary { op, lhs, rhs } => {
            work.push(EvalStep::Binary(*op));
            work.push(EvalStep::Eval(*rhs));
            work.push(EvalStep::Eval(*lhs));
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            work.push(EvalStep::IfBranch {
                then_e: *then_branch,
                else_e: *else_branch,
            });
            work.push(EvalStep::Eval(*cond));
        }
        Expr::Block { stmts, tail } => {
            let tail_e = (*tail)?;
            work.push(EvalStep::Eval(tail_e));
            for &sid in stmts.iter().rev() {
                if let Some(Stmt::Bind { targets, value, .. }) = ast.stmt(sid)
                    && let Some(BindTarget::Name(name)) = targets.first()
                {
                    work.push(EvalStep::Bind(*name));
                    work.push(EvalStep::Eval(*value));
                }
            }
        }
        Expr::Call { callee, args } => {
            let Some(Expr::Name(sym)) = ast.expr(*callee) else {
                return None;
            };
            work.push(EvalStep::Call(*sym, args.len()));
            for arg in args.iter().rev() {
                work.push(EvalStep::Eval(arg.value?));
            }
        }
        _ => return None,
    }
    Some(())
}

/// Strictly iterative numeric AST evaluator for pure arithmetic/math expressions.
pub(super) fn eval_numeric_ast(
    ast: &AstArena,
    root: ExprId,
    env: &FastHashMap<SymId, f64>,
    interner: &Interner,
) -> Option<f64> {
    let mut local_env = env.clone();
    let mut work = vec![EvalStep::Eval(root)];
    let mut vals: Vec<f64> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            EvalStep::Eval(eid) => {
                step_eval_expr(ast, eid, &local_env, interner, &mut work, &mut vals)?;
            }
            EvalStep::Unary(UnaryOp::Neg) => {
                let v = vals.pop().unwrap_or(0.0);
                vals.push(-v);
            }
            EvalStep::Unary(_) => return None,
            EvalStep::Binary(op) => {
                let r = vals.pop().unwrap_or(0.0);
                let l = vals.pop().unwrap_or(0.0);
                vals.push(eval_binop(op, l, r)?);
            }
            EvalStep::IfBranch { then_e, else_e } => {
                let c = vals.pop().unwrap_or(0.0);
                work.push(EvalStep::Eval(if c != 0.0 { then_e } else { else_e? }));
            }
            EvalStep::Bind(name) => {
                let v = vals.pop().unwrap_or(0.0);
                let prev = local_env.insert(name, v);
                work.insert(0, EvalStep::PopEnv(name, prev));
            }
            EvalStep::PopEnv(name, prev) => {
                if let Some(p) = prev {
                    local_env.insert(name, p);
                } else {
                    local_env.remove(&name);
                }
            }
            EvalStep::Call(sym, arity) => {
                let start = vals.len().checked_sub(arity)?;
                let call_args: Vec<f64> = vals.drain(start..).collect();
                vals.push(eval_math_builtin(interner.resolve(sym)?, &call_args)?);
            }
        }
    }
    vals.pop()
}

fn eval_binop(op: BinOp, l: f64, r: f64) -> Option<f64> {
    match op {
        BinOp::Add => Some(l + r),
        BinOp::Sub => Some(l - r),
        BinOp::Mul => Some(l * r),
        BinOp::Div => Some(l / r),
        BinOp::Lt => Some(f64::from(u8::from(l < r))),
        BinOp::Le => Some(f64::from(u8::from(l <= r))),
        BinOp::Gt => Some(f64::from(u8::from(l > r))),
        BinOp::Ge => Some(f64::from(u8::from(l >= r))),
        BinOp::Eq => Some(f64::from(u8::from(l == r))),
        BinOp::Ne => Some(f64::from(u8::from(l != r))),
        _ => None,
    }
}

fn eval_math_builtin(name: &str, args: &[f64]) -> Option<f64> {
    match (name, args) {
        ("abs", [x]) => Some(x.abs()),
        ("sqrt", [x]) => Some(x.sqrt()),
        ("sin", [x]) => Some(x.sin()),
        ("cos", [x]) => Some(x.cos()),
        ("exp", [x]) => Some(x.exp()),
        ("ln", [x]) => Some(x.ln()),
        ("min", [a, b]) => Some(a.min(*b)),
        ("max", [a, b]) => Some(a.max(*b)),
        ("fma", [a, b, c]) => Some(a.mul_add(*b, *c)),
        _ => None,
    }
}

/// Evaluates `fast_body` and `spec_body` over a deterministic sample grid and certifies
/// `|fast(x) - spec(x)| <= abs_tol + rel_tol * |spec(x)|` via [`check_approx_oracle`].
#[expect(
    clippy::too_many_arguments,
    reason = "internal AST check threads arena, interner, and report"
)]
pub(super) fn certify_relational_bound(
    ast: &AstArena,
    interner: &Interner,
    spec: RefinesSpec,
    fast_params: &[Param],
    fast_body: ExprId,
    spec_params: &[Param],
    spec_body: ExprId,
    report: &mut LemmaRefinesReport,
) {
    let oracle_spec = ApproxAnnotSpec {
        rel_err: spec.rel_tol.clone(),
        abs_err: Some(spec.abs_tol.clone()),
        prefer: Some(ApproxPreferHint::Speed),
        strategy: None,
        span: spec.span,
    };
    let grids: Vec<Vec<f64>> = fast_params
        .iter()
        .map(|p| param_sample_grid(ast, p, interner))
        .collect();
    let points = cartesian_points(&grids, MAX_SAMPLE_POINTS);
    let mut checked = 0usize;
    let mut max_err = 0.0_f64;
    let mut fast_env = FastHashMap::default();
    let mut spec_env = FastHashMap::default();
    for pt in &points {
        fast_env.clear();
        spec_env.clear();
        for (idx, &v) in pt.iter().enumerate() {
            fast_env.insert(fast_params[idx].name, v);
            spec_env.insert(spec_params[idx].name, v);
        }
        let (Some(fv), Some(sv)) = (
            eval_numeric_ast(ast, fast_body, &fast_env, interner),
            eval_numeric_ast(ast, spec_body, &spec_env, interner),
        ) else {
            continue;
        };
        checked += 1;
        let diff = (fv - sv).abs();
        if diff.is_finite() && diff > max_err {
            max_err = diff;
        }
        let fast_val = OracleValue::from_f64(fv);
        let spec_val = OracleValue::from_f64(sv);
        if let ApproxOracleVerdict::Fail { failure, .. } =
            check_approx_oracle(&fast_val, &spec_val, &oracle_spec)
        {
            report.diags.push(DiagDoc::error(E_REFINES_BOUND_VIOLATED, spec.span, format!(
                    "`@refines` error bound violated at sample {pt:?}: fast={fv}, spec={sv} ({failure:?})"
                )));
            report.refines.push(CheckedRefinesSite {
                spec,
                samples_checked: checked,
                max_abs_err_f64: max_err,
                verified: false,
            });
            return;
        }
    }
    report.refines.push(CheckedRefinesSite {
        spec,
        samples_checked: checked,
        max_abs_err_f64: max_err,
        verified: true,
    });
}

fn param_sample_grid(ast: &AstArena, param: &Param, interner: &Interner) -> Vec<f64> {
    if let Some(ty_id) = param.ty
        && base_type_name(ast, ty_id, interner) == Some("int")
    {
        return vec![0.0, 1.0, 2.0, 4.0];
    }
    F64_SAMPLES.to_vec()
}

fn cartesian_points(grids: &[Vec<f64>], limit: usize) -> Vec<Vec<f64>> {
    if grids.is_empty() {
        return vec![Vec::new()];
    }
    let mut acc: Vec<Vec<f64>> = vec![Vec::new()];
    for g in grids {
        let mut next = Vec::new();
        for prefix in &acc {
            for &val in g {
                if next.len() >= limit {
                    return next;
                }
                let mut row = prefix.clone();
                row.push(val);
                next.push(row);
            }
        }
        acc = next;
    }
    acc
}

pub(super) fn base_type_name<'a>(
    ast: &AstArena,
    mut tid: zed_syntax::ast::TypeId,
    interner: &'a Interner,
) -> Option<&'a str> {
    while let Some(Type::Range { base, .. }) = ast.ty(tid) {
        tid = *base;
    }
    match ast.ty(tid)? {
        Type::Name(path) => path.last().and_then(|sym| interner.resolve(*sym)),
        _ => None,
    }
}
