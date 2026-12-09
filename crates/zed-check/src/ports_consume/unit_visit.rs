//! Expression visitors and `DistinctKeys` injectivity witness checks for
//! `check_unit_ports` (`R5-03/ddg-static-gen-b`, `F-11`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{BindTarget, CallArg, ElseArm, Expr, ExprId, ForGen, MatchArm, PushTarget};

use super::facets::extract_port_spec_from_facets;
use super::parse_must_consume_facet;
use super::unit_check::{EnterForBodyStep, PortStep, PortWalkCtx};
use super::walk::{
    collect_pat_atoms, collect_pat_binders, must_consume_site_tag, port_facet_name_tag,
    unwrap_facet_chain,
};
use crate::descent::numeric_expr::{AffineExpr, extract_affine_expr};
use crate::ports::{
    PureRegionKind, PushAckCheck, check_port_descriptor, check_port_purity_with_key_witness,
    check_push_ack_bubbling, check_retry_or_hedge_allowed,
};

pub(super) fn check_via(ctx: &mut PortWalkCtx<'_>, eid: ExprId, span: Span) {
    let Some((sym, wire, codec)) = ctx.env.codec_facts.via.get(&eid) else {
        return;
    };
    let Some(port) = ctx.ports.get(sym) else {
        return;
    };
    let mut handled = ctx.handled_atoms.clone();
    handled.extend(&ctx.ret_atoms);
    let view = crate::codec::ViaViewCheck {
        port_stream: port.with_wire_type(*wire),
        codec,
        required_class: None,
        enclosing_pure_regions: &ctx.regions,
        in_nonblocking_fn: ctx.in_nonblocking,
        handled_decode_atoms: &handled,
        must_handle_decode_errors: true,
        via_span: span,
    };
    if let Err(diags) = crate::codec::check_port_via_codec(&view, &mut ctx.env.arena, ctx.interner)
    {
        for diag in diags {
            ctx.env.push_diag(diag);
        }
    }
}

pub(super) fn check_port_read(ctx: &mut PortWalkCtx<'_>, sym: SymId, span: Span) {
    if ctx.regions.is_empty() {
        return;
    }
    if let Some(spec) = ctx.ports.get(&sym).copied()
        && let Err(d) = check_port_purity_with_key_witness(
            &spec,
            &ctx.regions,
            false,
            false,
            span,
            ctx.interner,
        )
    {
        ctx.env.push_diag(*d);
    }
}

pub(super) fn visit_for_expr(
    gens: &[ForGen],
    guard: Option<ExprId>,
    body: ExprId,
    work: &mut Vec<PortStep>,
) {
    let mut key_binders = Vec::with_capacity(gens.len());
    let mut all_syms = Vec::new();
    for g in gens {
        let first = match g.binders.first() {
            Some(BindTarget::Name(s)) => Some(*s),
            _ => None,
        };
        key_binders.push(first);
        for b in &g.binders {
            if let BindTarget::Name(s) = b {
                all_syms.push(*s);
            }
        }
    }
    work.push(PortStep::EnterForBody(Box::new(EnterForBodyStep {
        key_binders,
        all_syms,
        guard,
        body,
    })));
    for g in gens.iter().rev() {
        work.push(PortStep::Expr {
            eid: g.iter,
            bound_sym: None,
        });
    }
}

pub(super) fn enter_for_body(
    ctx: &mut PortWalkCtx<'_>,
    key_binders: Vec<Option<SymId>>,
    all_syms: Vec<SymId>,
    guard: Option<ExprId>,
    body: ExprId,
    work: &mut Vec<PortStep>,
) {
    let (port_mark, shadow_mark) = ctx.mark_scope();
    let binder_mark = ctx.active_for_binders.len();
    work.push(PortStep::PopScope {
        port_mark,
        shadow_mark,
    });
    work.push(PortStep::PopBinders(binder_mark));
    work.push(PortStep::PopRegion);
    work.push(PortStep::Expr {
        eid: body,
        bound_sym: None,
    });
    if let Some(g) = guard {
        work.push(PortStep::Expr {
            eid: g,
            bound_sym: None,
        });
    }
    for sym in all_syms {
        if let Some(prev) = ctx.ports.remove(&sym) {
            ctx.port_undo.push((sym, Some(prev)));
        }
        if ctx.active_for_binders.contains(&Some(sym)) {
            ctx.shadowed_binders.push(sym);
        }
    }
    ctx.regions.push(PureRegionKind::Fam);
    ctx.active_for_binders.extend(key_binders);
}

pub(super) fn visit_with_facet(
    ctx: &mut PortWalkCtx<'_>,
    eid: ExprId,
    bound_sym: Option<SymId>,
    span: Span,
    work: &mut Vec<PortStep>,
) {
    let mc_tag = must_consume_site_tag(eid);
    if let Err(diag) = parse_must_consume_facet(ctx.ast, eid, mc_tag, ctx.interner) {
        ctx.env.push_diag(*diag);
    }
    let port_tag = port_facet_name_tag(ctx.ast, eid, bound_sym);
    if let Some((spec, has_retry)) =
        extract_port_spec_from_facets(ctx.ast, eid, port_tag, ctx.interner)
    {
        for d in check_port_descriptor(&spec, ctx.in_nonblocking, ctx.interner) {
            ctx.env.push_diag(d);
        }
        if has_retry && let Err(d) = check_retry_or_hedge_allowed(&spec, span, ctx.interner) {
            ctx.env.push_diag(*d);
        }
        if let Some(bsym) = bound_sym {
            work.push(PortStep::BindPort {
                sym: bsym,
                spec: Box::new(spec),
            });
        }
    } else if let Some(bsym) = bound_sym {
        work.push(PortStep::ShadowNames(Box::new([bsym])));
    }
    let mut fargs = Vec::new();
    let base = unwrap_facet_chain(ctx.ast, eid, &mut fargs);
    for arg in fargs {
        work.push(PortStep::Expr {
            eid: arg,
            bound_sym: None,
        });
    }
    work.push(PortStep::Expr {
        eid: base,
        bound_sym: None,
    });
}

pub(super) fn visit_index_expr(
    ctx: &mut PortWalkCtx<'_>,
    eid: ExprId,
    span: Span,
    work: &mut Vec<PortStep>,
) {
    let mut keys = Vec::new();
    let mut base = eid;
    while let Some(Expr::Index { receiver, index }) = ctx.ast.expr(base) {
        keys.push(*index);
        base = *receiver;
    }
    keys.reverse();
    if !ctx.regions.is_empty()
        && let Some(Expr::Name(sym)) = ctx.ast.expr(base)
        && let Some(spec) = ctx.ports.get(sym).copied()
    {
        let has_inj = keys_are_injective(ctx, &keys);
        if let Err(d) = check_port_purity_with_key_witness(
            &spec,
            &ctx.regions,
            false,
            has_inj,
            span,
            ctx.interner,
        ) {
            ctx.env.push_diag(*d);
        }
        for &k in keys.iter().rev() {
            work.push(PortStep::Expr {
                eid: k,
                bound_sym: None,
            });
        }
        return;
    }
    for &k in keys.iter().rev() {
        work.push(PortStep::Expr {
            eid: k,
            bound_sym: None,
        });
    }
    work.push(PortStep::Expr {
        eid: base,
        bound_sym: None,
    });
}

pub(super) fn visit_match_expr(
    ctx: &PortWalkCtx<'_>,
    scrutinee: ExprId,
    arms: &[MatchArm],
    work: &mut Vec<PortStep>,
) {
    for arm in arms.iter().rev() {
        let mut binders = Vec::new();
        collect_pat_binders(ctx.ast, arm.pat, &mut binders);
        if !binders.is_empty() {
            let (port_mark, shadow_mark) = ctx.mark_scope();
            work.push(PortStep::PopScope {
                port_mark,
                shadow_mark,
            });
        }
        work.push(PortStep::Expr {
            eid: arm.body,
            bound_sym: None,
        });
        if let Some(g) = arm.guard {
            work.push(PortStep::Expr {
                eid: g,
                bound_sym: None,
            });
        }
        if !binders.is_empty() {
            work.push(PortStep::ShadowNames(binders.into_boxed_slice()));
        }
    }
    work.push(PortStep::Expr {
        eid: scrutinee,
        bound_sym: None,
    });
}

pub(super) fn visit_else_expr(
    ctx: &mut PortWalkCtx<'_>,
    inner: ExprId,
    arms: &[ElseArm],
    work: &mut Vec<PortStep>,
) {
    for arm in arms.iter().rev() {
        let mut binders = Vec::new();
        if let Some(pid) = arm.pat {
            collect_pat_binders(ctx.ast, pid, &mut binders);
        }
        if !binders.is_empty() {
            let (port_mark, shadow_mark) = ctx.mark_scope();
            work.push(PortStep::PopScope {
                port_mark,
                shadow_mark,
            });
        }
        work.push(PortStep::Expr {
            eid: arm.body,
            bound_sym: None,
        });
        if !binders.is_empty() {
            work.push(PortStep::ShadowNames(binders.into_boxed_slice()));
        }
    }
    let prev_h = ctx.handled_atoms.len();
    for arm in arms {
        if let Some(pid) = arm.pat {
            collect_pat_atoms(ctx.ast, pid, &mut ctx.handled_atoms);
        }
    }
    work.push(PortStep::PopHandled(prev_h));
    work.push(PortStep::Expr {
        eid: inner,
        bound_sym: None,
    });
}

pub(super) fn visit_method_expr(
    ctx: &PortWalkCtx<'_>,
    receiver: ExprId,
    method: SymId,
    args: &[CallArg],
    work: &mut Vec<PortStep>,
) {
    let region = match ctx.interner.resolve(method) {
        Some("map" | "remap" | "reindex") => Some(PureRegionKind::Reindex),
        Some("filter" | "where" | "discard") => Some(PureRegionKind::Discard),
        Some("fold" | "reduce" | "scan") => Some(PureRegionKind::Fold),
        _ => None,
    };
    if region.is_some() {
        work.push(PortStep::PopRegion);
    }
    for a in args.iter().rev() {
        if let Some(v) = a.value {
            work.push(PortStep::Expr {
                eid: v,
                bound_sym: None,
            });
        } else if let Some(sym) = a.label {
            work.push(PortStep::ReadSym { sym, span: a.span });
        }
    }
    if let Some(r) = region {
        work.push(PortStep::PushRegion(r));
    }
    work.push(PortStep::Expr {
        eid: receiver,
        bound_sym: None,
    });
}

pub(super) fn check_push_target(ctx: &mut PortWalkCtx<'_>, target: &PushTarget, span: Span) {
    let Some(raw_name) = target.port.or_else(|| target.path.last().copied()) else {
        return;
    };
    let spec = ctx.ports.get(&raw_name).copied().or_else(|| {
        let base_str = ctx.interner.resolve(raw_name)?.strip_suffix('\'')?;
        let base_sym = ctx.interner.get(base_str)?;
        ctx.ports.get(&base_sym).copied()
    });
    let Some(spec) = spec else {
        return;
    };
    let has_inj = keys_are_injective(ctx, &target.keys);
    if let Err(d) =
        check_port_purity_with_key_witness(&spec, &ctx.regions, true, has_inj, span, ctx.interner)
    {
        ctx.env.push_diag(*d);
    }
    let ack_chk = PushAckCheck {
        port: spec,
        ack_is_read: false,
        handled_atoms: ctx.handled_atoms.clone(),
        declared_return_atoms: ctx.ret_atoms.clone(),
        push_span: span,
    };
    if let Err(d) = check_push_ack_bubbling(&ack_chk, ctx.interner) {
        ctx.env.push_diag(*d);
    }
}

fn keys_are_injective(ctx: &PortWalkCtx<'_>, keys: &[ExprId]) -> bool {
    if ctx.regions.is_empty()
        || !ctx.regions.iter().all(|r| *r == PureRegionKind::Fam)
        || ctx.active_for_binders.is_empty()
        || keys.len() != ctx.active_for_binders.len()
    {
        return false;
    }
    let mut required: FastHashSet<SymId> = FastHashSet::default();
    for b_opt in &ctx.active_for_binders {
        let Some(b) = b_opt else {
            return false;
        };
        if ctx.shadowed_binders.contains(b) || !required.insert(*b) {
            return false;
        }
    }
    let mut matched: FastHashSet<SymId> = FastHashSet::default();
    for &key_expr in keys {
        let var = match extract_affine_expr(ctx.ast, ctx.interner, key_expr) {
            Some(AffineExpr::VarOffset { var, .. } | AffineExpr::NegVarOffset { var, .. }) => var,
            _ => return false,
        };
        if !required.contains(&var) || !matched.insert(var) {
            return false;
        }
    }
    matched.len() == required.len()
}
