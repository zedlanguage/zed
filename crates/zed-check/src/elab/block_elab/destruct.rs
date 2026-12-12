//! ZIR and `zed-kernel` lowering of default-local / dot-exposed (`R9-04`)
//! record destructuring (`{ a, b: x } = r;`, `.{ a, b } = r;`,
//! `{ .a, b } = r;`): each target projects its source field by name, with
//! plain and tuple bindings delegating to the positional lowering.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_kernel::{Term, TermId};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindDestructShape, BindTarget, Decl, DotBindMeta, ExprId, PushTarget, Stmt, StmtId,
};
use zed_zir::{
    ConstVal, EdgeFact, NodeId, PrimOp, RegionId, ValueId, ValueRepr, ZirModule, ZirType,
};

use crate::elab::ElabError;
use crate::elab::block_elab::stdio_push::checked_stdio_push_port;
use crate::elab::kernel_bridge::{KernelLowerer, def_sym};
use crate::elab::kernel_bridge_flow::gen_loop::{klet, ktuple_get, kvar};
use crate::elab::kernel_bridge_step::{KBlockItem, KStep};
use crate::elab::lower_discard::wrap_kbind_targets;
use crate::elab::lower_expr_call::bind_targets;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, pop_val};
use crate::elab::lower_local_decl::LocalFuncStep;
use crate::elab::unwrap_annotated;

/// Projection from a binding's RHS expression onto one target inside a loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LoopBindProj {
    /// Single plain binding (`x = rhs;` or `x' = rhs;`).
    Whole,
    /// Positional element of a multi-target / tuple destructuring binding.
    TupleIdx(usize),
    /// Named field of a record destructuring binding (`{ a, b: x } = rhs;`).
    RecordField(SymId),
}

/// Computes the [`LoopBindProj`] for target `idx` of a binding with optional `meta`.
#[must_use]
pub(crate) fn loop_bind_proj(
    targets: &[BindTarget],
    meta: Option<&DotBindMeta>,
    idx: usize,
) -> LoopBindProj {
    if let Some(m) = meta
        && let BindDestructShape::Record { fields, .. } = &m.destruct
        && let Some(f) = fields.get(idx)
    {
        return LoopBindProj::RecordField(f.field);
    }
    if targets.len() == 1 {
        LoopBindProj::Whole
    } else {
        LoopBindProj::TupleIdx(idx)
    }
}

/// Projects a lowered ZIR RHS value according to `proj`.
pub(crate) fn project_zir_loop_val(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    val: ValueId,
    proj: LoopBindProj,
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    match proj {
        LoopBindProj::Whole => val,
        LoopBindProj::TupleIdx(idx) => {
            let i = u32::try_from(idx).unwrap_or(u32::MAX);
            ctx.emit_prim(reg, PrimOp::TupleGet(i), &[val], fact, span)
        }
        LoopBindProj::RecordField(field) => {
            ctx.emit_prim(reg, PrimOp::RecordGet(field), &[val], fact, span)
        }
    }
}

/// Projects a lowered `zed-kernel` RHS term according to `proj`.
pub(crate) fn project_kernel_loop_val(
    ctx: &mut KernelLowerer<'_>,
    val: TermId,
    proj: LoopBindProj,
    span: Span,
) -> TermId {
    match proj {
        LoopBindProj::Whole => val,
        LoopBindProj::TupleIdx(idx) => ktuple_get(val, idx, span, ctx),
        LoopBindProj::RecordField(field) => ctx
            .arena
            .alloc_spanned(Term::Field { target: val, field }, span),
    }
}

/// Extracts `(targets, value, meta, span)` from a `Stmt::Bind` or annotated
/// `Stmt::Decl(Decl::Bind)` so branch/loop lowerers handle both identically.
pub(crate) fn stmt_bind_parts(
    ast: &AstArena,
    sid: StmtId,
) -> Option<(&[BindTarget], ExprId, Option<&DotBindMeta>, Span)> {
    let sspan = ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
    match ast.stmt(sid) {
        Some(Stmt::Bind { targets, value, .. }) => {
            Some((targets.as_slice(), *value, ast.stmt_dot_meta(sid), sspan))
        }
        Some(Stmt::Decl(raw)) => {
            let did = unwrap_annotated(ast, *raw);
            let dspan = ast.decl_span(did).unwrap_or(sspan);
            match ast.decl(did) {
                Some(Decl::Bind { targets, value, .. }) => {
                    Some((targets.as_slice(), *value, ast.decl_dot_meta(did), dspan))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Extracts `ExprId` from `Stmt::Expr(e)` or `Stmt::Decl(Decl::Expr(e))`.
pub(crate) fn stmt_expr_part(ast: &AstArena, sid: StmtId) -> Option<ExprId> {
    match ast.stmt(sid) {
        Some(Stmt::Expr(e)) => Some(*e),
        Some(Stmt::Decl(raw)) => match ast.decl(unwrap_annotated(ast, *raw)) {
            Some(Decl::Expr(e)) => Some(*e),
            _ => None,
        },
        _ => None,
    }
}

/// Wraps kernel `body` in `Let` bindings for a `gen_loop_tree` statement,
/// projecting record fields by name for record destructuring or tuple slots otherwise.
pub(crate) fn wrap_ktree_bound(
    ctx: &mut KernelLowerer<'_>,
    bound: &[Option<SymId>],
    vt: TermId,
    mut body: TermId,
    span: Span,
) -> TermId {
    if let Some(fields) = ctx.typed.blocks.record_destructs.get(&span) {
        let tmp = ctx.fresh_sym();
        for (opt, &field) in bound.iter().zip(fields).rev() {
            if let Some(synth) = *opt {
                let target = kvar(tmp, span, ctx);
                let proj = ctx.arena.alloc_spanned(Term::Field { target, field }, span);
                body = klet(synth, proj, body, span, ctx);
            }
        }
        return klet(tmp, vt, body, span, ctx);
    }
    if let [Some(name)] = bound {
        return klet(*name, vt, body, span, ctx);
    }
    let tmp = ctx.fresh_sym();
    for (idx, opt) in bound.iter().enumerate().rev() {
        if let Some(synth) = *opt {
            let proj = ktuple_get(kvar(tmp, span, ctx), idx, span, ctx);
            body = klet(synth, proj, body, span, ctx);
        }
    }
    klet(tmp, vt, body, span, ctx)
}

/// Builds an `O(1)`-type-size `ZirType::Array` edge fact over deduplicated
/// element types so `K` nested `Gamma` barriers never clone `O(G)`/`O(L)` tuples.
pub(crate) fn dedup_array_fact(tys: impl Iterator<Item = ZirType>) -> EdgeFact {
    let mut distinct: Vec<ZirType> = Vec::new();
    for ty in tys {
        if !distinct.contains(&ty) {
            distinct.push(ty);
        }
    }
    if distinct.is_empty() {
        return EdgeFact::typed(ZirType::Unit);
    }
    let elem = if distinct.len() == 1 {
        distinct.pop().unwrap_or(ZirType::Unknown)
    } else {
        ZirType::Union(distinct)
    };
    EdgeFact::typed(ZirType::Array(Box::new(elem)))
}

/// Binds block-statement `targets` to ZIR value `val` (record fields by name
/// for record destructuring, otherwise positional tuple elements).
pub(crate) fn bind_block_targets(
    ctx: &mut ZirLowerer<'_>,
    targets: &[BindTarget],
    val: ValueId,
    span: Span,
) {
    let typed = ctx.typed;
    let Some(fields) = typed.blocks.record_destructs.get(&span) else {
        bind_targets(ctx, targets, val, span);
        return;
    };
    for (target, &field) in targets.iter().zip(fields) {
        if let BindTarget::Name(sym) = *target
            && let Some(&def_id) = ctx.binder_defs.get(&(sym, span))
        {
            let fact = ctx.def_fact(def_id);
            let elem = ctx.emit_prim(ctx.cur_region, PrimOp::RecordGet(field), &[val], fact, span);
            ctx.bind_local(def_id, Some(sym), elem);
        }
    }
}

/// Wraps kernel `body` in `Let` bindings for block-statement `targets` bound
/// to `val_term` (record fields by name for record destructuring).
pub(crate) fn wrap_kbind(
    ctx: &mut KernelLowerer<'_>,
    targets: &[BindTarget],
    wild_slots: &[usize],
    val_term: TermId,
    mut body: TermId,
    span: Span,
) -> TermId {
    let typed = ctx.typed;
    let Some(fields) = typed.blocks.record_destructs.get(&span) else {
        return wrap_kbind_targets(ctx, targets, wild_slots, val_term, body, span);
    };
    let tmp = ctx.fresh_sym();
    for (target, &field) in targets.iter().zip(fields).rev() {
        if let BindTarget::Name(sym) = *target
            && let Some(&d) = ctx.binder_defs.get(&(sym, span))
        {
            let target_ref = ctx.arena.alloc_spanned(Term::Var(tmp), span);
            let proj = ctx.arena.alloc_spanned(
                Term::Field {
                    target: target_ref,
                    field,
                },
                span,
            );
            let name = def_sym(d);
            body = ctx.arena.alloc_spanned(
                Term::Let {
                    name,
                    value: proj,
                    body,
                },
                span,
            );
        }
    }
    ctx.arena.alloc_spanned(
        Term::Let {
            name: tmp,
            value: val_term,
            body,
        },
        span,
    )
}

/// Schedules ZIR lowering for a `Stmt::Push` / `Decl::Push`, emitting a real
/// `PortCall { op: PortOp::Push }` for `stdout`/`stderr` targets (or discarding
/// other push values) and binding any acknowledgment target
/// (`[.]ack = port <- val;`) to `ConstVal::Unit` in scope afterwards.
pub(crate) fn push_zir_push_stmt(
    ctx: &mut ZirLowerer<'_>,
    target: Option<&PushTarget>,
    ack: Option<(SymId, bool)>,
    e: ExprId,
    span: Span,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) {
    if let Some((ack_sym, _)) = ack
        && let Some(&def_id) = ctx.binder_defs.get(&(ack_sym, span))
    {
        let unit_v = ctx.emit_const(
            ctx.cur_region,
            ConstVal::Unit,
            EdgeFact::typed(ZirType::Unit),
            span,
        );
        vals.push(unit_v);
        work.push(LowerStep::BindLocalDef {
            def_id,
            name: ack_sym,
        });
    }
    let finish = match target.and_then(|t| checked_stdio_push_port(ctx.interner, ctx.typed, t, e)) {
        Some(port) => LowerStep::FinishPortPush(port, span),
        None => LowerStep::PopDiscard,
    };
    work.extend([finish, LowerStep::PopNonTail, LowerStep::EnterExpr(e)]);
    ctx.non_tail_depth += 1;
}

/// Schedules `zed-kernel` lowering for a `Stmt::Push` / `Decl::Push`, emitting
/// `Term::Port(PortOp::Push)` for `stdout`/`stderr` targets (or discarding
/// other push values) and binding any acknowledgment target
/// (`[.]ack = port <- val;`) afterwards.
pub(crate) fn push_kpush_stmt(
    ctx: &mut KernelLowerer<'_>,
    target: Option<&PushTarget>,
    ack: Option<(SymId, bool)>,
    e: ExprId,
    span: Span,
    items: &mut Vec<KBlockItem>,
    stmt_chunks: &mut Vec<Vec<KStep>>,
) {
    if let Some(port) = target.and_then(|t| checked_stdio_push_port(ctx.interner, ctx.typed, t, e))
    {
        if let Some((ack_sym, _)) = ack {
            let synth = ctx.binder_or_fresh(ack_sym, span);
            stmt_chunks.push(vec![
                KStep::BindLocalSym {
                    name: ack_sym,
                    synth,
                },
                KStep::FinishPortPush(port, span),
                KStep::PopNonTail,
                KStep::EnterExpr(e),
                KStep::PushNonTail,
            ]);
            items.push(KBlockItem::BindDef { sym: synth, span });
        } else {
            items.push(KBlockItem::Discard);
            stmt_chunks.push(vec![
                KStep::FinishPortPush(port, span),
                KStep::PopNonTail,
                KStep::EnterExpr(e),
                KStep::PushNonTail,
            ]);
        }
        return;
    }
    items.push(KBlockItem::Discard);
    let Some((ack_sym, _)) = ack else {
        stmt_chunks.push(vec![
            KStep::PopNonTail,
            KStep::EnterExpr(e),
            KStep::PushNonTail,
        ]);
        return;
    };
    let synth = ctx.binder_or_fresh(ack_sym, span);
    stmt_chunks.push(vec![
        KStep::BindLocalSym {
            name: ack_sym,
            synth,
        },
        KStep::PushUnit(span),
        KStep::PopNonTail,
        KStep::EnterExpr(e),
        KStep::PushNonTail,
    ]);
    items.push(KBlockItem::BindDef { sym: synth, span });
}

/// Finalizes a lifted zero-capture local function, restores the enclosing
/// lexical environment, and records its surface symbol for punned arguments
/// without binding it as a runtime closure value.
pub(crate) fn finish_zir_local_func(
    ctx: &mut ZirLowerer<'_>,
    st: LocalFuncStep,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let body_val = pop_val(vals);
    ctx.set_region_results(st.body_rid, &[body_val]);
    ctx.cur_region = st.saved.region;
    ctx.def_values = st.saved.def_values;
    ctx.scope_syms = st.saved.scope_syms;
    ctx.def_undo = st.saved.def_undo;
    ctx.sym_undo = st.saved.sym_undo;
    ctx.this_val = st.saved.this_val;
    ctx.non_tail_depth = st.saved.non_tail_depth;
    let prev_s = ctx.scope_syms.insert(st.name, st.def_id);
    ctx.sym_undo.push((st.name, prev_s));
    let _ = (st.fid, st.span);
    Ok(())
}

/// Resolves the sound output [`EdgeFact`] for a ZIR `Gamma` whose branches may
/// exit via early `return` with a concrete or `Mixed` representation differing
/// from the syntactic `if` expression's surviving-branch type.
pub(crate) fn resolve_gamma_out_fact(
    module: &ZirModule,
    branches: &[RegionId],
    out_fact: &EdgeFact,
) -> Option<EdgeFact> {
    resolve_gamma_slot_fact(module, branches, 0, out_fact)
}

pub(crate) fn resolve_gamma_slot_fact(
    module: &ZirModule,
    branches: &[RegionId],
    slot: usize,
    out_fact: &EdgeFact,
) -> Option<EdgeFact> {
    let out_r = out_fact.value_repr();
    if out_r == ValueRepr::Mixed {
        return None;
    }
    let conflict = branches.iter().any(|&br| {
        let Some(f) = module
            .regions
            .get(br)
            .and_then(|r| r.results.get(slot).copied())
            .and_then(|v| module.edge_fact(v))
        else {
            return false;
        };
        let br_r = f.value_repr();
        br_r != out_r
            || (out_r == ValueRepr::UnboxedScalar
                && std::mem::discriminant(&out_fact.ty) != std::mem::discriminant(&f.ty))
    });
    conflict.then(|| {
        EdgeFact::unknown()
            .with_purity(out_fact.purity)
            .with_cost(out_fact.cost)
    })
}

pub(crate) fn emit_gamma_multi(
    ctx: &mut ZirLowerer<'_>,
    region: RegionId,
    pred: ValueId,
    branches: &[RegionId],
    out_facts: &[EdgeFact],
    span: Span,
) -> Vec<ValueId> {
    let eff: Vec<EdgeFact> = out_facts
        .iter()
        .enumerate()
        .map(|(slot, f)| {
            resolve_gamma_slot_fact(ctx.builder.module(), branches, slot, f)
                .unwrap_or_else(|| f.clone())
        })
        .collect();
    let res = ctx
        .builder
        .emit_gamma(region, pred, &[], branches, &eff, span);
    ctx.try_zir(res, (NodeId(0), vec![ValueId(0); out_facts.len()]))
        .1
}
