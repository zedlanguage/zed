//! Lowering of surface `m.stdout <- expr;` / `m.stderr <- expr;` push statements
//! into real RVSDG `NodeKind::PortCall { op: PortOp::Push }` nodes (with linear
//! per-region `ZirType::State(port)` token threading) and matching `zed-kernel`
//! `Term::Port(PortOp::Push)` terms (`R9-05/aot-cli-stdio`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_kernel::{PortOp as KernelPortOp, Term, TermId};
use zed_span::Span;
use zed_syntax::ast::PushTarget;
use zed_zir::{ConstVal, EdgeFact, NodeId, PortOp as ZirPortOp, RegionId, ValueId, ZirType};

use crate::elab::block_elab::destruct::resolve_gamma_out_fact;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_step::pop_term;
use crate::elab::lower_expr_step::{ZirLowerer, pop_val};

const STDIO_PORT_NAMES: [&str; 2] = ["stderr", "stdout"];

/// Seeds `child` (`GammaBranch`) with any active stdio `ZirType::State(port)`
/// tokens already held by `parent` so pushes inside conditional branches thread
/// linearly instead of minting duplicate root tokens (`O(1)` per branch).
pub(crate) fn inherit_parent_port_states(
    ctx: &mut ZirLowerer<'_>,
    parent: RegionId,
    child: RegionId,
) {
    for name in STDIO_PORT_NAMES {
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
    for name in STDIO_PORT_NAMES {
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
    matches!(interner.resolve(sym), Some("stdout" | "stderr")).then_some(sym)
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
