//! Strictly iterative AST-to-[`FixedExpr`] DAG lowering with lazy parameter seeding,
//! block/branch/float/`abs`/`min`/`max` support, and topological root compaction
//! (`R6-01b/fixed-quant`, `design/04-05 §5`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::Rat;
use zed_syntax::ast::{AstArena, BinOp, BindTarget, Decl, Expr, ExprId, InitTarget, Stmt, UnaryOp};

use crate::inexact::{DeadBranchOracle, parse_decimal_rat_exact};
use crate::lit::{parse_int_lexeme, parse_rat_lit};

use super::ast_call::{QuantWalkCtx, resolve_q_call_def, resolve_q_named_def};
use super::fixed_check::FixedExpr;
use super::fixed_site::{ParamBound, collect_param_bounds};
use super::fixed_witness::compact_fixed_dag;
use super::parse_ty::QuantCarrierType;

enum LowerStep {
    Eval(ExprId),
    PushNone,
    BindLocal(SymId),
    Shadow(Vec<SymId>),
    ExitScope(usize),
    RecordReturn,
    UnaryNeg,
    Binary(BinOp),
    Abs,
    Min,
    Max,
    Join,
}

struct LowerState {
    nodes: Vec<FixedExpr>,
    locals: FastHashMap<SymId, Option<u32>>,
    undo: Vec<(SymId, Option<Option<u32>>)>,
    param_bounds: FastHashMap<SymId, ParamBound>,
    this_bound: Option<ParamBound>,
    this_node: Option<u32>,
    return_nodes: Vec<u32>,
    unlowerable_return: bool,
    stack: Vec<LowerStep>,
    vals: Vec<Option<u32>>,
}

/// Lowers `body` iteratively into a compacted, topologically ordered [`FixedExpr`] DAG
/// whose final element is the exact lowered return root (`None` if `body` depends on an
/// unbounded or non-lowerable expression).
pub(super) fn lower_fixed_body_dag<D: DeadBranchOracle>(
    ctx: &QuantWalkCtx<'_>,
    dead: &D,
    env: &FastHashMap<SymId, QuantCarrierType>,
    body: ExprId,
) -> Option<Vec<FixedExpr>> {
    let param_bounds = collect_param_bounds(
        ctx.typed,
        ctx.interner,
        ctx.fn_params,
        ctx.fn_param_tys,
        env,
    );
    let this_bound = ctx.this_fixed().map(|fs| ParamBound {
        name: "this".to_owned(),
        lo: fs.min_rat(),
        hi: fs.max_rat(),
        spec: Some(fs),
    });
    let mut st = LowerState {
        nodes: Vec::new(),
        locals: FastHashMap::default(),
        undo: Vec::new(),
        param_bounds,
        this_bound,
        this_node: None,
        return_nodes: Vec::new(),
        unlowerable_return: false,
        stack: vec![LowerStep::Eval(body)],
        vals: Vec::new(),
    };

    while let Some(step) = st.stack.pop() {
        run_lower_step(ctx, dead, &mut st, step);
    }

    if st.unlowerable_return {
        return None;
    }
    let tail_opt = st.vals.pop().flatten();
    let mut roots = st.return_nodes;
    if let Some(t) = tail_opt {
        roots.push(t);
    }
    let mut iter = roots.into_iter();
    let mut root = iter.next()?;
    for r in iter {
        let id = u32::try_from(st.nodes.len()).ok()?;
        st.nodes.push(FixedExpr::Join(root, r));
        root = id;
    }
    compact_fixed_dag(&st.nodes, root)
}

fn run_lower_step<D: DeadBranchOracle>(
    ctx: &QuantWalkCtx<'_>,
    dead: &D,
    st: &mut LowerState,
    step: LowerStep,
) {
    match step {
        LowerStep::Eval(eid) => sched_lower_expr(ctx, dead, st, eid),
        LowerStep::PushNone => st.vals.push(None),
        LowerStep::BindLocal(sym) => {
            let v = st.vals.pop().flatten();
            let prev = st.locals.insert(sym, v);
            st.undo.push((sym, prev));
        }
        LowerStep::Shadow(syms) => {
            for sym in syms {
                let prev = st.locals.insert(sym, None);
                st.undo.push((sym, prev));
            }
        }
        LowerStep::ExitScope(mark) => {
            while st.undo.len() > mark {
                if let Some((sym, prev)) = st.undo.pop() {
                    match prev {
                        Some(v) => {
                            st.locals.insert(sym, v);
                        }
                        None => {
                            st.locals.remove(&sym);
                        }
                    }
                }
            }
        }
        LowerStep::RecordReturn => match st.vals.pop().flatten() {
            Some(id) => st.return_nodes.push(id),
            None => st.unlowerable_return = true,
        },
        LowerStep::UnaryNeg => push_unary(st, FixedExpr::Neg),
        LowerStep::Abs => push_unary(st, FixedExpr::Abs),
        LowerStep::Binary(op) => push_bin(st, op),
        LowerStep::Min => push_pair(st, FixedExpr::Min),
        LowerStep::Max => push_pair(st, FixedExpr::Max),
        LowerStep::Join => push_pair(st, FixedExpr::Join),
    }
}

fn push_unary(st: &mut LowerState, ctor: fn(u32) -> FixedExpr) {
    let res = st.vals.pop().flatten().and_then(|a| {
        let id = u32::try_from(st.nodes.len()).ok()?;
        st.nodes.push(ctor(a));
        Some(id)
    });
    st.vals.push(res);
}

fn push_pair(st: &mut LowerState, ctor: fn(u32, u32) -> FixedExpr) {
    let b = st.vals.pop().flatten();
    let a = st.vals.pop().flatten();
    let res = a.zip(b).and_then(|(x, y)| {
        let id = u32::try_from(st.nodes.len()).ok()?;
        st.nodes.push(ctor(x, y));
        Some(id)
    });
    st.vals.push(res);
}

fn push_bin(st: &mut LowerState, op: BinOp) {
    match op {
        BinOp::Add => push_pair(st, FixedExpr::Add),
        BinOp::Sub => push_pair(st, FixedExpr::Sub),
        BinOp::Mul => push_pair(st, FixedExpr::Mul),
        _ => {
            let _ = st.vals.pop();
            let _ = st.vals.pop();
            st.vals.push(None);
        }
    }
}

fn sched_lower_expr<D: DeadBranchOracle>(
    ctx: &QuantWalkCtx<'_>,
    dead: &D,
    st: &mut LowerState,
    eid: ExprId,
) {
    if dead.is_dead(eid) {
        st.vals.push(None);
        return;
    }
    let Some(expr) = ctx.ast.expr(eid) else {
        st.vals.push(None);
        return;
    };
    match expr {
        Expr::Name(sym) => lower_name(st, *sym),
        Expr::This => lower_this(st),
        Expr::Int(sym) => {
            let v = ctx
                .interner
                .resolve(*sym)
                .and_then(|s| parse_int_lexeme(s, false))
                .map(Rat::from_int);
            push_const_rat(st, v);
        }
        Expr::Rat(sym) => {
            let v = ctx.interner.resolve(*sym).and_then(parse_rat_lit);
            push_const_rat(st, v);
        }
        Expr::Float(sym) => {
            let v = ctx.interner.resolve(*sym).and_then(parse_decimal_rat_exact);
            push_const_rat(st, v);
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        } => {
            st.stack.push(LowerStep::UnaryNeg);
            st.stack.push(LowerStep::Eval(*operand));
        }
        Expr::Binary {
            op: op @ (BinOp::Add | BinOp::Sub | BinOp::Mul),
            lhs,
            rhs,
        } => {
            st.stack.push(LowerStep::Binary(*op));
            st.stack.push(LowerStep::Eval(*rhs));
            st.stack.push(LowerStep::Eval(*lhs));
        }
        Expr::Call { callee, args } => sched_lower_call(ctx, st, eid, *callee, args),
        Expr::MethodCall { method, .. } | Expr::MutMethodCall { method, .. } => {
            lower_fixed_named_call(ctx, st, eid, *method);
        }
        Expr::If {
            then_branch,
            else_branch,
            ..
        } => sched_lower_if(dead, st, *then_branch, *else_branch),
        Expr::Block { stmts, tail } => sched_lower_block(ctx.ast, st, stmts, *tail),
        Expr::Annotated { expr: inner, .. } | Expr::WithFacet { base: inner, .. } => {
            st.stack.push(LowerStep::Eval(*inner));
        }
        _ => st.vals.push(None),
    }
}

fn lower_name(st: &mut LowerState, sym: SymId) {
    if let Some(local) = st.locals.get(&sym) {
        st.vals.push(*local);
        return;
    }
    if let Some(pb) = st.param_bounds.get(&sym)
        && let Ok(id) = u32::try_from(st.nodes.len())
    {
        st.nodes.push(FixedExpr::Input {
            name: pb.name.clone(),
            lo: pb.lo.clone(),
            hi: pb.hi.clone(),
            spec: pb.spec,
        });
        st.locals.insert(sym, Some(id));
        st.vals.push(Some(id));
        return;
    }
    st.vals.push(None);
}

fn lower_this(st: &mut LowerState) {
    if let Some(id) = st.this_node {
        st.vals.push(Some(id));
        return;
    }
    if let Some(tb) = &st.this_bound
        && let Ok(id) = u32::try_from(st.nodes.len())
    {
        st.nodes.push(FixedExpr::Input {
            name: tb.name.clone(),
            lo: tb.lo.clone(),
            hi: tb.hi.clone(),
            spec: tb.spec,
        });
        st.this_node = Some(id);
        st.vals.push(Some(id));
        return;
    }
    st.vals.push(None);
}

fn push_const_rat(st: &mut LowerState, val: Option<Rat>) {
    let res = val.and_then(|r| {
        let id = u32::try_from(st.nodes.len()).ok()?;
        st.nodes.push(FixedExpr::Const(r));
        Some(id)
    });
    st.vals.push(res);
}

fn sched_lower_call(
    ctx: &QuantWalkCtx<'_>,
    st: &mut LowerState,
    eid: ExprId,
    callee: ExprId,
    args: &[zed_syntax::ast::CallArg],
) {
    if let Some(Expr::Name(sym)) = ctx.ast.expr(callee) {
        let arg_ids: Vec<ExprId> = args.iter().filter_map(|a| a.value).collect();
        if arg_ids.len() == args.len() {
            match (ctx.interner.resolve(*sym), arg_ids.as_slice()) {
                (Some("abs"), [a]) => {
                    st.stack.push(LowerStep::Abs);
                    st.stack.push(LowerStep::Eval(*a));
                    return;
                }
                (Some("min"), [a, b]) => {
                    st.stack.push(LowerStep::Min);
                    st.stack.push(LowerStep::Eval(*b));
                    st.stack.push(LowerStep::Eval(*a));
                    return;
                }
                (Some("max"), [a, b]) => {
                    st.stack.push(LowerStep::Max);
                    st.stack.push(LowerStep::Eval(*b));
                    st.stack.push(LowerStep::Eval(*a));
                    return;
                }
                _ => {}
            }
        }
    }
    if let Some(did) = resolve_q_call_def(ctx, eid, callee)
        && let Some(sig) = ctx.fn_sigs.get(&did)
        && let Some(QuantCarrierType::Fixed(fs)) = sig.ret
        && let Ok(id) = u32::try_from(st.nodes.len())
    {
        let cname = ctx
            .resolved
            .def(did)
            .and_then(|d| ctx.interner.resolve(d.name))
            .unwrap_or("call")
            .to_owned();
        st.nodes.push(FixedExpr::Input {
            name: cname,
            lo: fs.min_rat(),
            hi: fs.max_rat(),
            spec: Some(fs),
        });
        st.vals.push(Some(id));
        return;
    }
    st.vals.push(None);
}

fn lower_fixed_named_call(ctx: &QuantWalkCtx<'_>, st: &mut LowerState, eid: ExprId, method: SymId) {
    if let Some(did) = resolve_q_named_def(ctx, eid, method)
        && let Some(sig) = ctx.fn_sigs.get(&did)
        && let Some(QuantCarrierType::Fixed(fs)) = sig.ret
        && let Ok(id) = u32::try_from(st.nodes.len())
    {
        let mname = ctx.interner.resolve(method).unwrap_or("method").to_owned();
        st.nodes.push(FixedExpr::Input {
            name: mname,
            lo: fs.min_rat(),
            hi: fs.max_rat(),
            spec: Some(fs),
        });
        st.vals.push(Some(id));
        return;
    }
    st.vals.push(None);
}

fn sched_lower_if<D: DeadBranchOracle>(
    dead: &D,
    st: &mut LowerState,
    then_branch: ExprId,
    else_branch: Option<ExprId>,
) {
    let live_then = (!dead.is_dead(then_branch)).then_some(then_branch);
    let live_else = else_branch.filter(|eb| !dead.is_dead(*eb));
    match (live_then, live_else) {
        (Some(t), None) => st.stack.push(LowerStep::Eval(t)),
        (None, Some(e)) => st.stack.push(LowerStep::Eval(e)),
        (Some(t), Some(e)) => {
            st.stack.push(LowerStep::Join);
            st.stack.push(LowerStep::Eval(e));
            st.stack.push(LowerStep::Eval(t));
        }
        (None, None) => st.vals.push(None),
    }
}

fn sched_lower_bind(st: &mut LowerState, targets: &[BindTarget], value: ExprId) {
    if let [BindTarget::Name(sym)] = targets {
        st.stack.push(LowerStep::BindLocal(*sym));
        st.stack.push(LowerStep::Eval(value));
    } else {
        let syms: Vec<SymId> = targets
            .iter()
            .filter_map(|t| match t {
                BindTarget::Name(s) => Some(*s),
                BindTarget::Wild => None,
            })
            .collect();
        if !syms.is_empty() {
            st.stack.push(LowerStep::Shadow(syms));
        }
    }
}

fn sched_lower_block(
    ast: &AstArena,
    st: &mut LowerState,
    stmts: &[zed_syntax::ast::StmtId],
    tail: Option<ExprId>,
) {
    st.stack.push(LowerStep::ExitScope(st.undo.len()));
    match tail {
        Some(t) => st.stack.push(LowerStep::Eval(t)),
        None => st.stack.push(LowerStep::PushNone),
    }
    for &sid in stmts.iter().rev() {
        match ast.stmt(sid) {
            Some(Stmt::Bind { targets, value, .. }) => sched_lower_bind(st, targets, *value),
            Some(&Stmt::Decl(mut did)) => {
                while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
                    did = *decl;
                }
                if let Some(Decl::Bind { targets, value, .. }) = ast.decl(did) {
                    sched_lower_bind(st, targets, *value);
                }
            }
            Some(Stmt::Initial { target, value, .. }) => match target {
                InitTarget::Typed { name, .. } => {
                    st.stack.push(LowerStep::BindLocal(*name));
                    st.stack.push(LowerStep::Eval(*value));
                }
                InitTarget::Names(syms) if !syms.is_empty() => {
                    st.stack.push(LowerStep::Shadow(syms.clone()));
                }
                _ => {}
            },
            Some(Stmt::Return(exprs)) => {
                if let [e] = exprs.as_slice() {
                    st.stack.push(LowerStep::RecordReturn);
                    st.stack.push(LowerStep::Eval(*e));
                } else {
                    st.unlowerable_return = true;
                }
            }
            _ => {}
        }
    }
}
