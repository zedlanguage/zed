//! Lowering of surface `m.stdout <- expr;` / `m.stderr <- expr;` push statements
//! into real RVSDG `NodeKind::PortCall { op: PortOp::Push }` nodes (with linear
//! per-region `ZirType::State(port)` token threading) and matching `zed-kernel`
//! `Term::Port(PortOp::Push)` terms (`R9-05/aot-cli-stdio`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_kernel::{PortOp as KernelPortOp, Term, TermId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, Expr, ExprId, PushTarget, Stmt};
use zed_zir::{
    ConstVal, EdgeFact, NodeId, ParamSpec, PortOp as ZirPortOp, RegionId, ValueId, ZirType,
};

use crate::cone_walk::walk_expr_preorder;
use crate::elab::block_elab::destruct::resolve_gamma_out_fact;
use crate::elab::block_elab::kfor_ops::KForState;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_flow::gen_loop::{KGenFrame, KGenFrameKind};
use crate::elab::kernel_bridge_step::{KStep, pop_term};
use crate::elab::lower_expr_step::{ZirLowerer, pop_val};
use crate::elab::unwrap_annotated;
use crate::env::TypedUnit;

const PORT_STATE_NAMES: [&str; 10] = [
    "stderr", "stdout", "stdin", "clock", "fs", "net", "proc", "log", "store", "policy",
];

/// Seeds `child` (`GammaBranch`) with any active stdio `ZirType::State(port)`
/// tokens already held by `parent` so pushes inside conditional branches thread
/// linearly instead of minting duplicate root tokens (`O(1)` per branch).
pub(crate) fn inherit_parent_port_states(
    ctx: &mut ZirLowerer<'_>,
    parent: RegionId,
    child: RegionId,
) {
    for name in PORT_STATE_NAMES {
        if let Some(sym) = ctx.interner.get(name)
            && let Some(&tok) = ctx.port_states.get(&(parent, sym))
        {
            ctx.port_states.insert((child, sym), tok);
        }
    }
}

/// Emits the ZIR `Gamma` for an `if..else` expression, threading any updated
/// stdio `ZirType::State(port)` tokens out of both branches and back into
/// `parent` so sequential pushes and conditional pushes remain strictly linear.
pub(crate) fn emit_if_gamma_with_ports(
    ctx: &mut ZirLowerer<'_>,
    parent: RegionId,
    cond_val: ValueId,
    else_rid: RegionId,
    then_rid: RegionId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let mut threaded: Vec<(SymId, ValueId, ValueId)> = Vec::new();
    for name in PORT_STATE_NAMES {
        let Some(sym) = ctx.interner.get(name) else {
            continue;
        };
        let parent_in = ctx.port_states.get(&(parent, sym)).copied();
        let else_out = ctx.port_states.remove(&(else_rid, sym));
        let then_out = ctx.port_states.remove(&(then_rid, sym));
        if (else_out != parent_in || then_out != parent_in)
            && let (Some(ev), Some(tv)) = (else_out, then_out)
        {
            threaded.push((sym, ev, tv));
        }
    }
    if threaded.is_empty() {
        return ctx.emit_gamma(parent, cond_val, &[], &[else_rid, then_rid], fact, span);
    }
    let else_val = ctx
        .builder
        .module()
        .regions
        .get(else_rid)
        .and_then(|r| r.results.first().copied())
        .unwrap_or(ValueId(0));
    let then_val = ctx
        .builder
        .module()
        .regions
        .get(then_rid)
        .and_then(|r| r.results.first().copied())
        .unwrap_or(ValueId(0));
    let mut else_res = Vec::with_capacity(1 + threaded.len());
    let mut then_res = Vec::with_capacity(1 + threaded.len());
    else_res.push(else_val);
    then_res.push(then_val);
    for &(_, ev, tv) in &threaded {
        else_res.push(ev);
        then_res.push(tv);
    }
    ctx.set_region_results(else_rid, &else_res);
    ctx.set_region_results(then_rid, &then_res);
    let branches = [else_rid, then_rid];
    let widened = resolve_gamma_out_fact(ctx.builder.module(), &branches, fact);
    let eff = widened.unwrap_or_else(|| fact.clone());
    let mut out_facts = Vec::with_capacity(1 + threaded.len());
    out_facts.push(eff);
    for &(sym, _, _) in &threaded {
        out_facts.push(EdgeFact::typed(ZirType::State(sym)));
    }
    let res = ctx
        .builder
        .emit_gamma(parent, cond_val, &[], &branches, &out_facts, span);
    let (_, outs) = ctx.try_zir(res, (NodeId(0), Vec::new()));
    for (idx, &(sym, _, _)) in threaded.iter().enumerate() {
        if let Some(&st_out) = outs.get(1 + idx) {
            ctx.port_states.insert((parent, sym), st_out);
        }
    }
    outs.first().copied().unwrap_or(ValueId(0))
}

/// Returns the interned `"stdout"` or `"stderr"` port symbol when `target` is an
/// unkeyed stdio push target (`stdout`, `m.stdout`, `m::stdout`, `stderr`,
/// `m.stderr`, or `m::stderr`), or `None` for non-stdio / keyed pushes.
#[must_use]
pub fn stdio_push_port_sym(interner: &Interner, target: &PushTarget) -> Option<SymId> {
    if !target.keys.is_empty() {
        return None;
    }
    let sym = if let Some(port) = target.port {
        port
    } else if target.path.len() <= 2 {
        *target.path.last()?
    } else {
        return None;
    };
    let qualified = target.port.is_some() || target.path.len() >= 2;
    match interner.resolve(sym) {
        Some("stdout" | "stderr") => Some(sym),
        Some("log") if qualified => Some(sym),
        _ => None,
    }
}

/// Returns `Some((port, qualified))` when `target` is an unkeyed stdio push
/// target, where `qualified` is `true` for `m.stdout` / `m::stdout` /
/// `m.stderr` / `m::stderr` and `false` for bare `stdout` / `stderr`.
#[must_use]
pub(crate) fn stdio_push_port_info(
    interner: &Interner,
    target: &PushTarget,
) -> Option<(SymId, bool)> {
    let port = stdio_push_port_sym(interner, target)?;
    let qualified = target.port.is_some() || target.path.len() >= 2;
    Some((port, qualified))
}

/// Returns `true` when a stdio push (`qualified` or bare) carries a real CLI
/// stdio payload (`m.stdout`/`m.stderr` or a `Utf8String` value), preserving
/// legacy non-string `stdout <- int` placeholders without registered CLI ports.
#[must_use]
pub(crate) fn is_live_stdio_push(typed: &TypedUnit, value: ExprId, qualified: bool) -> bool {
    qualified
        || typed.expr_type(value).is_some_and(|t| {
            crate::elab::lower_ty::lower_type_to_edge_fact(&typed.arena, t).ty == ZirType::Str
        })
}

/// Returns the interned stdio port symbol when `target` + `value` form a live
/// CLI stdio push (`m.stdout`/`m.stderr` or bare `stdout`/`stderr` with a
/// `Utf8String` payload).
#[must_use]
pub(crate) fn checked_stdio_push_port(
    interner: &Interner,
    typed: &TypedUnit,
    target: &PushTarget,
    value: ExprId,
) -> Option<SymId> {
    let (port, qualified) = stdio_push_port_info(interner, target)?;
    is_live_stdio_push(typed, value, qualified).then_some(port)
}

/// Extracts the value expression and optional `(port, qualified)` stdio port
/// info for a non-primed `Stmt::Push`, `Decl::Push`, or `Stmt::Emit` inside a
/// generation `loop` body.
#[must_use]
pub(crate) fn stmt_loop_push_or_emit(
    ast: &AstArena,
    interner: &Interner,
    sid: zed_syntax::ast::StmtId,
) -> Option<(ExprId, Option<(SymId, bool)>)> {
    use crate::elab::block_elab::is_loop_push_target;
    match ast.stmt(sid) {
        Some(Stmt::Push { target, value }) if is_loop_push_target(interner, target) => {
            Some((*value, stdio_push_port_info(interner, target)))
        }
        Some(Stmt::Emit { target, value }) => Some((
            *value,
            target
                .as_ref()
                .and_then(|t| stdio_push_port_info(interner, t)),
        )),
        Some(Stmt::Decl(raw)) => match ast.decl(unwrap_annotated(ast, *raw)) {
            Some(Decl::Push { target, value }) if is_loop_push_target(interner, target) => {
                Some((*value, stdio_push_port_info(interner, target)))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Completes a ZIR `m.stdout <- expr;` / `m.stderr <- expr;` statement by
/// emitting `NodeKind::PortCall { port, op: PortOp::Push }` and threading the
/// linear `ZirType::State(port)` token across sequential pushes in `cur_region`.
pub(crate) fn finish_zir_port_push(
    ctx: &mut ZirLowerer<'_>,
    port: SymId,
    span: Span,
    vals: &mut Vec<ValueId>,
) {
    let payload = pop_val(vals);
    let region = ctx.cur_region;
    let state_in = match ctx.port_states.get(&(region, port)).copied() {
        Some(prev) => prev,
        None => ctx.emit_const(region, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), span),
    };
    let out_fact = EdgeFact::typed(ZirType::State(port));
    let res = ctx.builder.emit_port_call(
        region,
        port,
        ZirPortOp::Push,
        &[state_in, payload],
        &[out_fact],
        span,
    );
    let (_, outs) = ctx.try_zir(res, (NodeId(0), Vec::new()));
    if let Some(&next_state) = outs.first() {
        ctx.port_states.insert((region, port), next_state);
    }
}

/// Completes a `zed-kernel` `m.stdout <- expr;` / `m.stderr <- expr;` statement
/// by wrapping the lowered payload term in `Term::Port(PortOp::Push { ... })`.
pub(crate) fn finish_kport_push(
    ctx: &mut KernelLowerer<'_>,
    port: SymId,
    span: Span,
    vals: &mut Vec<TermId>,
) {
    let value = pop_term(vals);
    let term = ctx.arena.alloc_spanned(
        Term::Port(KernelPortOp::Push {
            port,
            key: None,
            value,
        }),
        span,
    );
    vals.push(term);
}

/// Schedules `zed-kernel` lowering for a `for`-body expression, push, or emit
/// statement, pushing `KStep::FinishPortPush` whenever the target resolves to a
/// stdio port (`stdout` / `stderr`).
pub(super) fn push_kfor_eval_with_port(
    ctx: &mut KernelLowerer<'_>,
    st: KForState,
    expr: ExprId,
    stmt: Option<&Stmt>,
    span: Span,
    work: &mut Vec<KStep>,
) {
    let port = match stmt {
        Some(Stmt::Push { target, .. }) => {
            checked_stdio_push_port(ctx.interner, ctx.typed, target, expr)
        }
        Some(Stmt::Emit {
            target: Some(t), ..
        }) => checked_stdio_push_port(ctx.interner, ctx.typed, t, expr),
        _ => None,
    };
    ctx.gen_state.frames.push(KGenFrame {
        resume_at: work.len(),
        kind: KGenFrameKind::AdvanceFor(Box::new(st)),
    });
    if let Some(p) = port {
        work.push(KStep::FinishPortPush(p, span));
    }
    work.extend([
        KStep::PopNonTail,
        KStep::EnterExpr(expr),
        KStep::PushNonTail,
    ]);
}

/// Iteratively collects the canonical sorted set (`["stderr", "stdout"]`) of
/// stdio ports pushed inside `roots` (excluding nested `Lambda` / local
/// callable bodies) so `Theta` loops carry linear `ZirType::State(port)` tokens
/// only when needed (`O(|roots|)`).
#[must_use]
pub(crate) fn collect_stdio_push_ports(
    ast: &AstArena,
    interner: &Interner,
    typed: &TypedUnit,
    roots: &[ExprId],
) -> Vec<SymId> {
    let mut seen: FastHashSet<SymId> = FastHashSet::default();
    let mut skip_fns: FastHashSet<ExprId> = FastHashSet::default();
    for &root in roots {
        walk_expr_preorder(ast, root, |eid| {
            if skip_fns.remove(&eid) || matches!(ast.expr(eid), Some(Expr::Lambda { .. })) {
                return false;
            }
            if let Some(Expr::Call { callee, .. }) = ast.expr(eid)
                && let Some(Expr::Name(sym)) = ast.expr(*callee)
                && let Some(dom) = interner
                    .resolve(*sym)
                    .and_then(crate::elab::lower_ports::port_prelude_domain)
                && let Some(psym) = interner.get(dom)
            {
                seen.insert(psym);
            }
            if let Some(Expr::Block { stmts, .. }) = ast.expr(eid) {
                for &sid in stmts {
                    match ast.stmt(sid) {
                        Some(Stmt::Push { target, value })
                        | Some(Stmt::Emit {
                            target: Some(target),
                            value,
                        }) => {
                            if let Some(p) =
                                checked_stdio_push_port(interner, typed, target, *value)
                            {
                                seen.insert(p);
                            }
                        }
                        Some(Stmt::Decl(raw)) => match ast.decl(unwrap_annotated(ast, *raw)) {
                            Some(Decl::Push { target, value }) => {
                                if let Some(p) =
                                    checked_stdio_push_port(interner, typed, target, *value)
                                {
                                    seen.insert(p);
                                }
                            }
                            Some(
                                Decl::Function { params, body, .. }
                                | Decl::Method { params, body, .. },
                            ) => {
                                skip_fns.insert(*body);
                                for p in params {
                                    if let Some(d) = p.default {
                                        skip_fns.insert(d);
                                    }
                                }
                            }
                            _ => {}
                        },
                        _ => {}
                    }
                }
            }
            true
        });
    }
    if seen.is_empty() {
        return Vec::new();
    }
    PORT_STATE_NAMES
        .iter()
        .filter_map(|name| interner.get(name).filter(|s| seen.contains(s)))
        .collect()
}

/// Returns the active linear `ZirType::State(port)` token in `region`, minting
/// a zero-byte root push in `region` when none exists yet so nested `Theta`
/// loops receive a genuine linear state parameter rather than `ConstVal::Unit`.
pub(crate) fn ensure_zir_port_state(
    ctx: &mut ZirLowerer<'_>,
    region: RegionId,
    port: SymId,
    span: Span,
) -> ValueId {
    if let Some(&tok) = ctx.port_states.get(&(region, port)) {
        return tok;
    }
    let unit = ctx.emit_const(region, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), span);
    let out_fact = EdgeFact::typed(ZirType::State(port));
    let is_push_domain = matches!(
        ctx.interner.resolve(port),
        Some("stdout" | "stderr" | "log")
    );
    let res = if is_push_domain {
        let empty = ctx.emit_const(
            region,
            ConstVal::Str(String::new()),
            EdgeFact::typed(ZirType::Str),
            span,
        );
        ctx.builder.emit_port_call(
            region,
            port,
            ZirPortOp::Push,
            &[unit, empty],
            &[out_fact],
            span,
        )
    } else {
        let seed_op = ctx.emit_const(
            region,
            ConstVal::Int(zed_num::Int::zero()),
            EdgeFact::typed(ZirType::Int),
            span,
        );
        ctx.builder.emit_port_call(
            region,
            port,
            ZirPortOp::Sync,
            &[unit, seed_op],
            &[out_fact, EdgeFact::typed(ZirType::Unit)],
            span,
        )
    };
    let (_, outs) = ctx.try_zir(res, (NodeId(0), Vec::new()));
    let tok = outs.first().copied().unwrap_or(ValueId(0));
    ctx.port_states.insert((region, port), tok);
    tok
}

pub(crate) fn extend_port_facts(facts: &mut Vec<EdgeFact>, ports: &[SymId]) {
    for &p in ports {
        facts.push(EdgeFact::typed(ZirType::State(p)));
    }
}

pub(crate) fn with_port_facts(base: &[EdgeFact], ports: &[SymId]) -> Vec<EdgeFact> {
    let mut out = Vec::with_capacity(base.len() + ports.len());
    out.extend_from_slice(base);
    extend_port_facts(&mut out, ports);
    out
}

pub(crate) fn extend_port_specs(specs: &mut Vec<ParamSpec>, ports: &[SymId]) {
    for &p in ports {
        specs.push(ParamSpec::new(EdgeFact::typed(ZirType::State(p))));
    }
}

pub(crate) fn seed_region_ports(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    ports: &[SymId],
    params: &[ValueId],
    offset: usize,
) {
    for (idx, &p) in ports.iter().enumerate() {
        if let Some(&pv) = params.get(offset + idx) {
            ctx.port_states.insert((reg, p), pv);
        }
    }
}

pub(crate) fn collect_region_ports(
    ctx: &ZirLowerer<'_>,
    reg: RegionId,
    ports: &[SymId],
    out: &mut Vec<ValueId>,
) {
    for &p in ports {
        if let Some(&v) = ctx.port_states.get(&(reg, p)) {
            out.push(v);
        }
    }
}

pub(crate) fn ensure_and_collect_ports(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    ports: &[SymId],
    span: Span,
    out: &mut Vec<ValueId>,
) {
    for &p in ports {
        out.push(ensure_zir_port_state(ctx, reg, p, span));
    }
}

pub(crate) fn store_region_ports(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    ports: &[SymId],
    outs: &[ValueId],
    offset: usize,
) {
    for (idx, &p) in ports.iter().enumerate() {
        if let Some(&ov) = outs.get(offset + idx) {
            ctx.port_states.insert((reg, p), ov);
        }
    }
}
