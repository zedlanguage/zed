//! Elaboration hooks for `@intrinsic("<id>")`, `@cryptosafe`, and
//! `target::has_intrinsic("<id>")` into ZIR and `zed-kernel`
//! (`R9-04b/target-intrinsics-rust`, `design/05-04 §5b.1 & §5b.5`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Decl, DeclId, Expr, ExprId, Stmt, StmtId};
use zed_zir::{EdgeFact, FuncId, RegionId, ZirType};

use crate::cone_walk::walk_expr_preorder;
use crate::effects::{push_non_block_children, push_stmt_body_exprs};
use crate::elab::block_elab::stdio_push::{
    PORT_STATE_NAMES, checked_stdio_push_port, collect_stdio_push_ports, ensure_zir_port_state,
};
use crate::elab::block_plan::BranchSpec;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_step::{KCallKind, KStep};
use crate::elab::lower_expr_step::{CallFinishKind, LowerStep, ZirLowerer};
use crate::elab::{ElabError, unwrap_annotated};
use crate::intrinsics::{
    decl_has_cryptosafe_annot, extract_decl_intrinsic_annot, parse_intrinsic_annot_id,
    parse_target_has_intrinsic_call,
};

/// Returns `true` iff `root` contains any expression-level `@cryptosafe`
/// annotation, `with cryptosafe(...)` facet, or nested `@cryptosafe` declaration.
pub(crate) fn expr_contains_cryptosafe(ast: &AstArena, interner: &Interner, root: ExprId) -> bool {
    let mut stack = vec![root];
    let mut kids = Vec::new();
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        match expr {
            Expr::Annotated { annots, .. }
                if annots
                    .iter()
                    .any(|a| interner.resolve(a.name) == Some("cryptosafe")) =>
            {
                return true;
            }
            Expr::WithFacet { facet, .. } if interner.resolve(*facet) == Some("cryptosafe") => {
                return true;
            }
            Expr::Lambda { params, body } => {
                for p in params {
                    if let Some(d) = p.default {
                        stack.push(d);
                    }
                }
                stack.push(*body);
            }
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    stack.push(*t);
                }
                for &sid in stmts {
                    if let Some(Stmt::Decl(did)) = ast.stmt(sid)
                        && decl_has_cryptosafe_annot(ast, interner, *did)
                    {
                        return true;
                    }
                    if let Some(&Stmt::Decl(mut did)) = ast.stmt(sid) {
                        while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
                            did = *decl;
                        }
                        if let Some(Decl::Function { body, .. } | Decl::Method { body, .. }) =
                            ast.decl(did)
                        {
                            stack.push(*body);
                            continue;
                        }
                    }
                    kids.clear();
                    push_stmt_body_exprs(ast, sid, &mut kids);
                    stack.extend(kids.iter().copied());
                }
            }
            _ => {
                kids.clear();
                push_non_block_children(expr, &mut kids);
                stack.extend(kids.iter().copied());
            }
        }
    }
    false
}

/// Records `@intrinsic("<id>")` and `@cryptosafe` tags on `fid` inside the ZIR
/// module, covering declaration-level `@cryptosafe` on functions/methods as
/// well as expression-level `@cryptosafe { ... }` / `with cryptosafe(...)` scopes.
pub(crate) fn record_decl_intrinsic_and_cryptosafe(
    ctx: &mut ZirLowerer<'_>,
    raw_decl: DeclId,
    fid: FuncId,
    body: Option<ExprId>,
) {
    if let Some(annot) = extract_decl_intrinsic_annot(ctx.ast, ctx.interner, raw_decl)
        && let Ok(id) = parse_intrinsic_annot_id(ctx.ast, ctx.interner, annot)
    {
        ctx.builder.record_intrinsic(fid, id);
    }
    if decl_has_cryptosafe_annot(ctx.ast, ctx.interner, raw_decl)
        || body.is_some_and(|b| expr_contains_cryptosafe(ctx.ast, ctx.interner, b))
    {
        ctx.builder.record_cryptosafe(fid);
    }
}

fn bad_target_query_err(span: Span) -> ElabError {
    ElabError::UnsupportedExpr {
        kind: "invalid target::has_intrinsic argument",
        span,
    }
}

/// Schedules ZIR lowering for `target::has_intrinsic("<id>")` inside `enter_call`.
pub(crate) fn try_enter_target_has_intrinsic_zir(
    ctx: &ZirLowerer<'_>,
    call_id: ExprId,
    callee: ExprId,
    args: &[CallArg],
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Option<Result<(), ElabError>> {
    let parsed = parse_target_has_intrinsic_call(ctx.ast, ctx.interner, callee, args)?;
    let Ok(id) = parsed else {
        return Some(Err(bad_target_query_err(span)));
    };
    work.push(LowerStep::FinishCall {
        call_id,
        kind: CallFinishKind::TargetHasIntrinsic(id),
        arg_count: 0,
        ret_fact: EdgeFact::typed(ZirType::Bool),
        span,
    });
    Some(Ok(()))
}

/// Schedules `zed-kernel` lowering for `target::has_intrinsic("<id>")` inside `enter_kcall`.
pub(crate) fn try_enter_target_has_intrinsic_kernel(
    ctx: &KernelLowerer<'_>,
    call_id: ExprId,
    callee: ExprId,
    args: &[CallArg],
    span: Span,
    work: &mut Vec<KStep>,
) -> Option<Result<(), ElabError>> {
    let parsed = parse_target_has_intrinsic_call(ctx.ast, ctx.interner, callee, args)?;
    if parsed.is_err() {
        return Some(Err(bad_target_query_err(span)));
    }
    work.push(KStep::FinishCall {
        call_id,
        kind: KCallKind::TargetHasIntrinsic,
        arg_count: 0,
        span,
    });
    Some(Ok(()))
}

/// Returns the threaded port domains of a call expression targeting a port-threaded helper.
#[must_use]
pub(crate) fn call_helper_ports<'a>(
    ctx: &'a ZirLowerer<'_>,
    call_eid: ExprId,
    callee_eid: ExprId,
) -> Option<&'a [SymId]> {
    let def = ctx.typed.selected_call(call_eid).or_else(|| {
        match ctx.resolved.expr_resolution(callee_eid) {
            Some(Resolution::Single(d)) => Some(*d),
            _ => None,
        }
    })?;
    ctx.def_port_syms.get(&def).map(Vec::as_slice)
}

/// Records port domains touched by a `Call` or `MethodCall` expression into `seen`.
pub(crate) fn record_call_ports(ctx: &ZirLowerer<'_>, eid: ExprId, seen: &mut FastHashSet<SymId>) {
    match ctx.ast.expr(eid) {
        Some(Expr::Call { callee, .. }) => {
            if let Some(Expr::Name(sym)) = ctx.ast.expr(*callee)
                && let Some(dom) = ctx
                    .interner
                    .resolve(*sym)
                    .and_then(crate::elab::lower_ports::port_prelude_domain)
                && let Some(psym) = ctx.interner.get(dom)
            {
                seen.insert(psym);
            }
            if let Some(ps) = call_helper_ports(ctx, eid, *callee) {
                seen.extend(ps.iter().copied());
            }
        }
        Some(Expr::MethodCall { .. }) => {
            if let Some(ps) = call_helper_ports(ctx, eid, eid) {
                seen.extend(ps.iter().copied());
            }
        }
        _ => {}
    }
}

/// Returns `true` when `root` contains a Phase-2 port prelude call or a direct call to a
/// port-threaded helper so `enter_else` evaluates `base` in `parent` and keeps `port_states` linear.
#[must_use]
pub(crate) fn expr_contains_port_or_helper(ctx: &ZirLowerer<'_>, root: ExprId) -> bool {
    let mut found = false;
    walk_expr_preorder(ctx.ast, root, |eid| {
        if found {
            return false;
        }
        match ctx.ast.expr(eid) {
            Some(Expr::Call { callee, .. }) => {
                let is_builtin = matches!(ctx.ast.expr(*callee), Some(Expr::Name(sym))
                    if ctx.interner.resolve(*sym).is_some_and(crate::elab::lower_ports::is_port_prelude_name));
                if is_builtin || call_helper_ports(ctx, eid, *callee).is_some() {
                    found = true;
                    return false;
                }
            }
            Some(Expr::MethodCall { .. }) if call_helper_ports(ctx, eid, eid).is_some() => {
                found = true;
                return false;
            }
            _ => {}
        }
        true
    });
    found
}

/// Ensures `parent` holds an active `ZirType::State(port)` token for every port domain touched
/// inside either branch of an `if..else`, so one-sided branch port ops thread linearly out of `Gamma`.
pub(crate) fn seed_if_branch_ports(
    ctx: &mut ZirLowerer<'_>,
    parent: RegionId,
    then_br: &BranchSpec,
    else_br: &BranchSpec,
    span: Span,
) {
    let mut roots = Vec::new();
    for br in [then_br, else_br] {
        match br {
            BranchSpec::Expr(e) => roots.push(*e),
            BranchSpec::Seq {
                stmts,
                tail,
                prefix_discard,
                ..
            } => {
                roots.extend(prefix_discard.iter().copied());
                roots.extend(tail.iter().copied());
                for &sid in stmts.resolve(ctx.ast) {
                    push_stmt_body_exprs(ctx.ast, sid, &mut roots);
                }
            }
            BranchSpec::Unit => {}
        }
    }
    for p in collect_stdio_push_ports(ctx, &roots) {
        let _ = ensure_zir_port_state(ctx, parent, p, span);
    }
}

#[derive(Default)]
struct HelperPortScan {
    masks: FastHashMap<DefId, u16>,
    rev_edges: FastHashMap<DefId, Vec<DefId>>,
    called_directly: FastHashSet<DefId>,
    taken_as_val: FastHashSet<DefId>,
}

struct PortCandidates {
    entry_def: Option<DefId>,
    cands: Vec<(DefId, ExprId, bool)>,
    extra: Vec<ExprId>,
}

/// Computes the transitive set of linear port domains touched by each non-entry helper function
/// called directly in `top_decls`, populating `ctx.def_port_syms` (`O(V + E)`).
pub(crate) fn populate_helper_port_domains(
    ctx: &mut ZirLowerer<'_>,
    top_decls: &[DeclId],
    live_defs: Option<&FastHashSet<DefId>>,
) {
    let pc = collect_port_candidates(ctx, top_decls, live_defs);
    let cand_set: FastHashSet<DefId> = pc.cands.iter().map(|&(d, _, _)| d).collect();
    let mut scan = HelperPortScan::default();
    for &(d, b, _) in &pc.cands {
        scan_root_port_edges(ctx, Some(d), b, &cand_set, &mut scan);
    }
    for b in pc.extra {
        scan_root_port_edges(ctx, None, b, &cand_set, &mut scan);
    }
    propagate_port_masks(&mut scan);
    for (d, _, stub) in pc.cands {
        let m = scan.masks.get(&d).copied().unwrap_or(0);
        if m == 0
            || stub
            || Some(d) == pc.entry_def
            || !scan.called_directly.contains(&d)
            || scan.taken_as_val.contains(&d)
        {
            continue;
        }
        let syms: Vec<SymId> = PORT_STATE_NAMES
            .iter()
            .enumerate()
            .filter_map(|(i, name)| {
                ((m & (1u16 << i)) != 0)
                    .then(|| ctx.interner.get(name))
                    .flatten()
            })
            .collect();
        if !syms.is_empty() {
            ctx.def_port_syms.insert(d, syms);
        }
    }
}

fn collect_port_candidates(
    ctx: &ZirLowerer<'_>,
    top_decls: &[DeclId],
    live_defs: Option<&FastHashSet<DefId>>,
) -> PortCandidates {
    let main_sym = ctx.interner.get("main");
    let mut entry_def: Option<DefId> = None;
    let mut cands = Vec::new();
    let mut extra = Vec::new();
    for &raw_id in top_decls {
        let did = unwrap_annotated(ctx.ast, raw_id);
        match ctx.ast.decl(did) {
            Some(Decl::Function { name, body, .. }) => {
                if let Some(d) = ctx.resolved.decl_def(did)
                    && live_defs.is_none_or(|l| l.contains(&d))
                {
                    if Some(*name) == main_sym || entry_def.is_none() {
                        entry_def = Some(d);
                    }
                    let stub =
                        extract_decl_intrinsic_annot(ctx.ast, ctx.interner, raw_id).is_some();
                    cands.push((d, *body, stub));
                }
            }
            Some(Decl::Method { body, .. }) => {
                if let Some(d) = ctx.resolved.decl_def(did)
                    && live_defs.is_none_or(|l| l.contains(&d))
                {
                    if entry_def.is_none() {
                        entry_def = Some(d);
                    }
                    cands.push((d, *body, false));
                }
            }
            Some(Decl::Bind { value, .. } | Decl::Expr(value)) => extra.push(*value),
            _ => {}
        }
    }
    PortCandidates {
        entry_def,
        cands,
        extra,
    }
}

fn scan_root_port_edges(
    ctx: &ZirLowerer<'_>,
    caller_opt: Option<DefId>,
    root: ExprId,
    cands: &FastHashSet<DefId>,
    scan: &mut HelperPortScan,
) {
    let mut call_callees: FastHashSet<ExprId> = FastHashSet::default();
    walk_expr_preorder(ctx.ast, root, |eid| {
        match ctx.ast.expr(eid) {
            Some(Expr::Call { callee, .. }) => {
                call_callees.insert(*callee);
                if let Some(c) = caller_opt
                    && let Some(Expr::Name(sym)) = ctx.ast.expr(*callee)
                    && let Some(dom) = ctx
                        .interner
                        .resolve(*sym)
                        .and_then(crate::elab::lower_ports::port_prelude_domain)
                    && let Some(bit) = port_domain_bit(dom)
                {
                    *scan.masks.entry(c).or_insert(0) |= bit;
                }
                if let Some(tgt) = resolve_direct_cand(ctx, eid, *callee, cands) {
                    scan.called_directly.insert(tgt);
                    if let Some(c) = caller_opt {
                        scan.rev_edges.entry(tgt).or_default().push(c);
                    }
                }
            }
            Some(Expr::MethodCall { .. }) => {
                if let Some(tgt) = resolve_direct_cand(ctx, eid, eid, cands) {
                    scan.called_directly.insert(tgt);
                    if let Some(c) = caller_opt {
                        scan.rev_edges.entry(tgt).or_default().push(c);
                    }
                }
            }
            Some(Expr::Name(_)) if !call_callees.contains(&eid) => {
                if let Some(Resolution::Single(d)) = ctx.resolved.expr_resolution(eid)
                    && cands.contains(d)
                {
                    scan.taken_as_val.insert(*d);
                }
            }
            Some(Expr::Block { stmts, .. }) if caller_opt.is_some() => {
                let c = caller_opt.unwrap_or(DefId(0));
                for &sid in stmts {
                    if let Some(p) = stmt_push_port(ctx, sid)
                        && let Some(bit) = ctx.interner.resolve(p).and_then(port_domain_bit)
                    {
                        *scan.masks.entry(c).or_insert(0) |= bit;
                    }
                }
            }
            _ => {}
        }
        true
    });
}

fn propagate_port_masks(scan: &mut HelperPortScan) {
    let mut work: Vec<DefId> = scan
        .masks
        .iter()
        .filter_map(|(&d, &m)| (m != 0).then_some(d))
        .collect();
    while let Some(callee) = work.pop() {
        let cm = scan.masks.get(&callee).copied().unwrap_or(0);
        if let Some(callers) = scan.rev_edges.get(&callee) {
            for &caller in callers {
                let entry = scan.masks.entry(caller).or_insert(0);
                let next = *entry | cm;
                if next != *entry {
                    *entry = next;
                    work.push(caller);
                }
            }
        }
    }
}

fn port_domain_bit(name: &str) -> Option<u16> {
    PORT_STATE_NAMES
        .iter()
        .position(|&n| n == name)
        .map(|i| 1u16 << i)
}

fn resolve_direct_cand(
    ctx: &ZirLowerer<'_>,
    call_eid: ExprId,
    callee_eid: ExprId,
    cands: &FastHashSet<DefId>,
) -> Option<DefId> {
    let d = ctx.typed.selected_call(call_eid).or_else(|| {
        match ctx.resolved.expr_resolution(callee_eid) {
            Some(Resolution::Single(d)) => Some(*d),
            _ => None,
        }
    })?;
    cands.contains(&d).then_some(d)
}

fn stmt_push_port(ctx: &ZirLowerer<'_>, sid: StmtId) -> Option<SymId> {
    match ctx.ast.stmt(sid) {
        Some(
            Stmt::Push { target, value }
            | Stmt::Emit {
                target: Some(target),
                value,
            },
        ) => checked_stdio_push_port(ctx.interner, ctx.typed, target, *value),
        Some(Stmt::Decl(raw)) => match ctx.ast.decl(unwrap_annotated(ctx.ast, *raw)) {
            Some(Decl::Push { target, value }) => {
                checked_stdio_push_port(ctx.interner, ctx.typed, target, *value)
            }
            _ => None,
        },
        _ => None,
    }
}
