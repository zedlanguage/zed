//! Step-function type checking, operator-function validation, strategy-atom
//! parsing, failure-atom body scanning, and accumulator type widening helpers
//! for [`crate::scan::check`] (`R3-02b2`).

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, Stmt};
use zed_types::{TypeArena, TypeId, TypeNode, extract_atoms, is_subtype, without_atoms};

use crate::calls::ResolvedCallArg;
use crate::diag::{E_TYPE_MISMATCH, MismatchDiag, invalid_op_diag, type_mismatch_diag};
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::order::push_expr_children;
use crate::scan::carrier::{is_pure_bare_atom_set, widen_scan_acc_type};
use crate::scan::check::ScanMethodKind;
use crate::scan::synth::ScanStrategyOverride;

fn subtype_ok(arena: &mut TypeArena, sub: TypeId, sup: TypeId) -> bool {
    is_subtype(arena, sub, sup).unwrap_or(false)
}

pub(crate) struct StepCheckReq {
    pub(crate) kind: ScanMethodKind,
    pub(crate) raw_seed_ty: TypeId,
    pub(crate) acc_ty: TypeId,
    pub(crate) elem_ty: TypeId,
    pub(crate) step_arg: ResolvedCallArg,
    pub(crate) step_expr: Option<ExprId>,
}

fn check_subtype_or_diag(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    found: TypeId,
    expected: TypeId,
    span: Span,
    context: &str,
) {
    if !subtype_ok(&mut env.arena, found, expected) {
        let diag = type_mismatch_diag(
            &env.arena,
            inputs.interner,
            MismatchDiag {
                code: E_TYPE_MISMATCH,
                expected,
                found,
                span,
                expected_span: None,
                context,
                repairs: Vec::new(),
            },
        );
        push_constrained_diag(env, inputs.interner, diag);
    }
}

pub(crate) fn check_scan_step(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    req: StepCheckReq,
) -> (TypeId, TypeId) {
    if let Some(se) = req.step_expr
        && let Some(Expr::OpFunc(op)) = inputs.ast.expr(se)
    {
        return (
            env.arena.never,
            type_op_func_step(env, inputs, *op, req.acc_ty, req.elem_ty, req.step_arg.span),
        );
    }
    let fn_atoms = extract_atoms(&mut env.arena, req.step_arg.ty);
    let pure_fn = without_atoms(&mut env.arena, req.step_arg.ty);
    let mname = req.kind.as_str();
    match env.arena.get(pure_fn).cloned() {
        Some(TypeNode::Fn { params, ret }) if params.len() == 2 => {
            let sp = req.step_arg.span;
            let c0 = format!("initial accumulator seed for `{mname}`");
            check_subtype_or_diag(env, inputs, req.raw_seed_ty, params[0], sp, &c0);
            let c1 = format!("element argument to `{mname}` step function");
            check_subtype_or_diag(env, inputs, req.elem_ty, params[1], sp, &c1);
            let pure_ret = if is_pure_bare_atom_set(&env.arena, ret) {
                ret
            } else {
                without_atoms(&mut env.arena, ret)
            };
            if pure_ret != env.arena.never {
                let c2 = format!("accumulator feedback return of `{mname}` step");
                check_subtype_or_diag(env, inputs, pure_ret, params[0], sp, &c2);
            }
            (fn_atoms, ret)
        }
        _ => {
            let expected = env.arena.func([req.acc_ty, req.elem_ty], env.arena.any);
            let ctx = format!("step function for `{mname}`");
            check_subtype_or_diag(env, inputs, pure_fn, expected, req.step_arg.span, &ctx);
            (fn_atoms, req.acc_ty)
        }
    }
}

fn type_op_func_step(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    op: BinOp,
    acc_ty: TypeId,
    elem_ty: TypeId,
    span: Span,
) -> TypeId {
    let (int_t, rat_t, f64_t, f32_t, bool_t) = (
        env.arena.int_ty,
        env.arena.rat_ty,
        env.arena.f64_ty,
        env.arena.f32_ty,
        env.arena.bool_ty,
    );
    let ret = match op {
        BinOp::Add | BinOp::Mul => {
            if subtype_ok(&mut env.arena, acc_ty, int_t)
                && subtype_ok(&mut env.arena, elem_ty, int_t)
            {
                Some(int_t)
            } else if subtype_ok(&mut env.arena, acc_ty, rat_t)
                && subtype_ok(&mut env.arena, elem_ty, rat_t)
            {
                Some(rat_t)
            } else if subtype_ok(&mut env.arena, acc_ty, f64_t)
                && subtype_ok(&mut env.arena, elem_ty, f64_t)
            {
                Some(f64_t)
            } else if subtype_ok(&mut env.arena, acc_ty, f32_t)
                && subtype_ok(&mut env.arena, elem_ty, f32_t)
            {
                Some(f32_t)
            } else {
                None
            }
        }
        BinOp::And | BinOp::Or => (subtype_ok(&mut env.arena, acc_ty, bool_t)
            && subtype_ok(&mut env.arena, elem_ty, bool_t))
        .then_some(bool_t),
        BinOp::Concat => {
            if acc_ty == env.arena.str_ty && elem_ty == env.arena.str_ty {
                Some(env.arena.str_ty)
            } else if acc_ty == env.arena.bytes_ty && elem_ty == env.arena.bytes_ty {
                Some(env.arena.bytes_ty)
            } else if let (
                Some(TypeNode::Array { elem: e1, .. }),
                Some(TypeNode::Array { elem: e2, .. }),
            ) = (
                env.arena.get(acc_ty).cloned(),
                env.arena.get(elem_ty).cloned(),
            ) {
                let elem_u = env.arena.union([e1, e2]);
                Some(env.arena.array(elem_u))
            } else {
                None
            }
        }
        _ => None,
    };
    if let Some(ty) = ret {
        return ty;
    }
    let diag = invalid_op_diag(
        &env.arena,
        inputs.interner,
        span,
        op.as_str(),
        &[acc_ty, elem_ty],
        "operator is not valid for this scan accumulator and element type",
    );
    push_constrained_diag(env, inputs.interner, diag);
    acc_ty
}

pub(crate) fn parse_strategy_arg(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    arg: ResolvedCallArg,
) -> Option<ScanStrategyOverride> {
    if let Some(TypeNode::Atom(sym)) = env.arena.get(arg.ty)
        && let Some(name) = inputs.interner.resolve(*sym)
    {
        return match name {
            "parallel" => Some(ScanStrategyOverride::Parallel),
            "canonicalTree" => Some(ScanStrategyOverride::CanonicalTree),
            "sequential" => Some(ScanStrategyOverride::Sequential),
            _ => {
                let diag = invalid_op_diag(
                    &env.arena,
                    inputs.interner,
                    arg.span,
                    "scan",
                    &[arg.ty],
                    "expected `#parallel`, `#canonicalTree`, or `#sequential`",
                );
                push_constrained_diag(env, inputs.interner, diag);
                None
            }
        };
    }
    let diag = invalid_op_diag(
        &env.arena,
        inputs.interner,
        arg.span,
        "scan",
        &[arg.ty],
        "scan strategy argument must be `#parallel`, `#canonicalTree`, or `#sequential`",
    );
    push_constrained_diag(env, inputs.interner, diag);
    None
}

pub(crate) fn scan_body_has_failure_atoms(
    env: &mut TypeEnv,
    ast: &AstArena,
    step_expr: ExprId,
    allowed_fsm_atoms: Option<TypeId>,
) -> bool {
    let Some(Expr::Lambda { body, .. }) = ast.expr(step_expr) else {
        return false;
    };
    let mut stack = vec![*body];
    while let Some(eid) = stack.pop() {
        if let Some(ty) = env.expr_types.get(eid.0).copied() {
            let atoms = extract_atoms(&mut env.arena, ty);
            if atoms != env.arena.never {
                let allowed =
                    allowed_fsm_atoms.is_some_and(|fsm_ty| subtype_ok(&mut env.arena, ty, fsm_ty));
                if !allowed {
                    return true;
                }
            }
        }
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        if let Expr::Block { stmts, tail } = expr {
            stack.extend(tail.iter().copied());
            for &sid in stmts {
                if let Some(
                    Stmt::Bind { value: e, .. } | Stmt::Expr(e) | Stmt::Push { value: e, .. },
                ) = ast.stmt(sid)
                {
                    stack.push(*e);
                } else if let Some(Stmt::Return(es)) = ast.stmt(sid) {
                    stack.extend(es.iter().copied());
                }
            }
        } else {
            push_expr_children(expr, &mut stack);
        }
    }
    false
}

enum PeekStep {
    Visit(ExprId),
    PackTuple(usize),
    PackRecord(Vec<SymId>),
    PackArray(usize),
}

pub(crate) fn peek_init_acc_type(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    root: ExprId,
    elem_ty: TypeId,
) -> TypeId {
    let mut work = vec![PeekStep::Visit(root)];
    let mut vals: Vec<TypeId> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            PeekStep::PackTuple(n) => {
                let start = vals.len().saturating_sub(n);
                let elems: Vec<TypeId> = vals.drain(start..).collect();
                vals.push(env.arena.tuple(elems));
            }
            PeekStep::PackRecord(names) => {
                let start = vals.len().saturating_sub(names.len());
                let fvals: Vec<TypeId> = vals.drain(start..).collect();
                vals.push(env.arena.record(names.into_iter().zip(fvals)));
            }
            PeekStep::PackArray(n) => {
                let start = vals.len().saturating_sub(n);
                let elems: Vec<TypeId> = vals.drain(start..).collect();
                let u = env.arena.union(elems);
                vals.push(env.arena.array(u));
            }
            PeekStep::Visit(eid) => {
                peek_visit_expr(env, inputs, eid, elem_ty, &mut work, &mut vals);
            }
        }
    }
    vals.pop().unwrap_or(env.arena.any)
}

fn peek_visit_expr(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    eid: ExprId,
    elem_ty: TypeId,
    work: &mut Vec<PeekStep>,
    vals: &mut Vec<TypeId>,
) {
    match inputs.ast.expr(eid) {
        Some(Expr::Unary { operand, .. }) => work.push(PeekStep::Visit(*operand)),
        Some(Expr::Int(_)) => vals.push(env.arena.int_ty),
        Some(Expr::Rat(_)) => vals.push(env.arena.rat_ty),
        Some(Expr::Float(sym)) => {
            let is_f32 = inputs
                .interner
                .resolve(*sym)
                .is_some_and(|s| s.ends_with("f32"));
            vals.push(if is_f32 {
                env.arena.f32_ty
            } else {
                env.arena.f64_ty
            });
        }
        Some(Expr::Bool(_)) => vals.push(env.arena.bool_ty),
        Some(Expr::String(_) | Expr::StringInterp { .. }) => vals.push(env.arena.str_ty),
        Some(Expr::Atom(sym)) => vals.push(env.arena.atom(*sym)),
        Some(Expr::Name(sym)) => {
            let ty = env
                .lookup_scope_sym(*sym)
                .and_then(|d| env.effective_type(d))
                .map_or(env.arena.any, |t| {
                    if is_pure_bare_atom_set(&env.arena, t) {
                        t
                    } else {
                        let pure = without_atoms(&mut env.arena, t);
                        widen_scan_acc_type(&mut env.arena, pure, false)
                    }
                });
            vals.push(ty);
        }
        Some(Expr::Array(elems)) => {
            if elems.is_empty() {
                let inner = match env.arena.get(elem_ty).cloned() {
                    Some(TypeNode::Array { elem, .. }) => elem,
                    _ => env.arena.never,
                };
                vals.push(env.arena.array(inner));
            } else {
                work.push(PeekStep::PackArray(elems.len()));
                for &e in elems.iter().rev() {
                    work.push(PeekStep::Visit(e));
                }
            }
        }
        Some(Expr::Tuple(elems)) => {
            work.push(PeekStep::PackTuple(elems.len()));
            for &e in elems.iter().rev() {
                work.push(PeekStep::Visit(e));
            }
        }
        Some(Expr::Record(fields)) => {
            let mut names = Vec::with_capacity(fields.len());
            let mut exprs = Vec::with_capacity(fields.len());
            for f in fields {
                if let Some(v) = f.value {
                    names.push(f.name);
                    exprs.push(v);
                }
            }
            work.push(PeekStep::PackRecord(names));
            for e in exprs.into_iter().rev() {
                work.push(PeekStep::Visit(e));
            }
        }
        _ => vals.push(env.arena.any),
    }
}
