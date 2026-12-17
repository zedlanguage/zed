//! Call-graph collection and call-by-value Z-combinator lowering for self and
//! mutually recursive functions in [`KernelLowerer`].

#![forbid(unsafe_code)]

mod callees;

use zed_ds::{DiGraph, DiGraphBuilder, NodeId as DsNodeId, tarjan_scc};
use zed_hash::FastHashMap;
use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{BindTarget, ExprId, Param};

use crate::elab::ElabError;
use crate::elab::kernel_bridge::{KTopBind, KernelLowerer, def_sym};

use self::callees::{CalleeDeps, collect_direct_callees};

/// Emits all top-level bindings and functions in unified Tarjan SCC dependency
/// order so top-level bindings calling pure functions and functions referencing
/// top-level bindings both see every dependency bound in `preamble`.
pub(crate) fn emit_items_in_scc_order(ctx: &mut KernelLowerer<'_>) -> Result<(), ElabError> {
    let mut binds: Vec<Option<KTopBind>> = std::mem::take(&mut ctx.top_binds)
        .into_iter()
        .map(Some)
        .collect();
    let bind_count = binds.len();
    if bind_count + ctx.func_order.len() == 0 {
        return Ok(());
    }
    let graph = build_top_item_graph(ctx, &binds);
    let sccs = tarjan_scc(&graph);
    for comp in &sccs.components {
        emit_scc_component(ctx, &graph, &mut binds, bind_count, comp)?;
    }
    Ok(())
}

struct TopItemIndex {
    by_def: FastHashMap<DefId, u32>,
    by_name: FastHashMap<SymId, u32>,
}

fn build_top_item_graph(ctx: &KernelLowerer<'_>, binds: &[Option<KTopBind>]) -> DiGraph {
    let bind_count = binds.len();
    let mut idx = TopItemIndex {
        by_def: FastHashMap::default(),
        by_name: FastHashMap::default(),
    };
    let mut scratch = Vec::new();
    for (bi, slot) in binds.iter().enumerate() {
        if let Some(b) = slot {
            scratch.clear();
            ctx.bind_def_ids(b, &mut scratch);
            let node_idx = u32::try_from(bi).unwrap_or(u32::MAX);
            for &d in &scratch {
                idx.by_def.insert(d, node_idx);
            }
            for target in &b.targets {
                if let BindTarget::Name(sym) = *target {
                    idx.by_name.insert(sym, node_idx);
                }
            }
        }
    }
    for (fi, &def_id) in ctx.func_order.iter().enumerate() {
        let node_idx = u32::try_from(bind_count + fi).unwrap_or(u32::MAX);
        idx.by_def.insert(def_id, node_idx);
        if let Some(info) = ctx.func_infos.get(&def_id)
            && !info.is_method
        {
            idx.by_name.insert(info.name, node_idx);
        }
    }
    let mut gb = DiGraphBuilder::with_nodes(bind_count + ctx.func_order.len());
    let mut deps = CalleeDeps::default();
    for (bi, slot) in binds.iter().enumerate() {
        if let Some(b) = slot {
            add_item_edges(ctx, &idx, bi, &[b.value], &[], &mut deps, &mut gb);
        }
    }
    let mut roots = Vec::new();
    for (fi, &def_id) in ctx.func_order.iter().enumerate() {
        if let Some(info) = ctx.func_infos.get(&def_id) {
            roots.clear();
            roots.push(info.body);
            roots.extend(info.params.iter().filter_map(|p| p.default));
            add_item_edges(
                ctx,
                &idx,
                bind_count + fi,
                &roots,
                &info.params,
                &mut deps,
                &mut gb,
            );
        }
    }
    gb.build()
}

fn add_item_edges(
    ctx: &KernelLowerer<'_>,
    idx: &TopItemIndex,
    src_idx: usize,
    roots: &[ExprId],
    shadowed_params: &[Param],
    deps: &mut CalleeDeps,
    gb: &mut DiGraphBuilder,
) {
    deps.defs.clear();
    deps.pun_syms.clear();
    for &expr in roots {
        collect_direct_callees(ctx.ast, ctx.resolved, ctx.typed, expr, deps);
    }
    let src = DsNodeId(u32::try_from(src_idx).unwrap_or(u32::MAX));
    for &dep in &deps.defs {
        if let Some(&dst) = idx.by_def.get(&dep) {
            gb.add_edge(src, DsNodeId(dst));
        }
    }
    if !deps.pun_syms.is_empty() {
        let shadowed: FastHashSet<SymId> = shadowed_params.iter().map(|p| p.name).collect();
        for &sym in &deps.pun_syms {
            if !shadowed.contains(&sym)
                && let Some(&dst) = idx.by_name.get(&sym)
            {
                gb.add_edge(src, DsNodeId(dst));
            }
        }
    }
}

fn emit_scc_component(
    ctx: &mut KernelLowerer<'_>,
    graph: &DiGraph,
    binds: &mut [Option<KTopBind>],
    bind_count: usize,
    comp: &[DsNodeId],
) -> Result<(), ElabError> {
    let mut fn_defs = Vec::new();
    for &u in comp {
        let raw = u.0 as usize;
        if raw < bind_count {
            if let Some(b) = binds[raw].take() {
                ctx.emit_single_bind(b)?;
            }
        } else {
            fn_defs.push((u, ctx.func_order[raw - bind_count]));
        }
    }
    match fn_defs.as_slice() {
        [] => Ok(()),
        &[(u, def_id)] => ctx.emit_single_func(def_id, graph.successors(u).contains(&u)),
        many => {
            let defs: Vec<DefId> = many.iter().map(|&(_, d)| d).collect();
            emit_mutual_scc(ctx, &defs)
        }
    }
}

fn alloc_tuple_get(ctx: &mut KernelLowerer<'_>, tup_sym: SymId, slot: usize, span: Span) -> TermId {
    let tup_ref = ctx.arena.alloc_spanned(Term::Var(tup_sym), span);
    let idx = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::Int(Int::from(slot as i64))), span);
    ctx.arena.alloc_spanned(
        Term::Prim {
            prim: Prim::TupleGet,
            args: vec![tup_ref, idx],
        },
        span,
    )
}

fn alloc_app(ctx: &mut KernelLowerer<'_>, callee: TermId, args: Vec<TermId>, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::App { callee, args }, span)
}

fn alloc_lam(ctx: &mut KernelLowerer<'_>, params: Vec<SymId>, body: TermId, span: Span) -> TermId {
    ctx.arena.alloc_spanned(Term::Lambda { params, body }, span)
}

fn alloc_let(
    ctx: &mut KernelLowerer<'_>,
    name: SymId,
    value: TermId,
    body: TermId,
    span: Span,
) -> TermId {
    ctx.arena
        .alloc_spanned(Term::Let { name, value, body }, span)
}

pub(crate) fn emit_mutual_scc(
    ctx: &mut KernelLowerer<'_>,
    defs: &[DefId],
) -> Result<(), ElabError> {
    let rec_fn_sym = ctx.fresh_sym();
    let mut lam_terms = Vec::with_capacity(defs.len());
    for &def_id in defs {
        if let Some(item) = lower_mutual_member(ctx, def_id, defs, rec_fn_sym)? {
            lam_terms.push(item);
        }
    }
    let span = Span::synthetic();
    let tup = ctx
        .arena
        .alloc_spanned(Term::Tuple(lam_terms.iter().map(|x| x.2).collect()), span);
    let pack = alloc_lam(ctx, vec![rec_fn_sym], tup, span);
    let fixed_tup = apply_thunk_z(ctx, pack, span);
    let scc_sym = ctx.fresh_sym();
    ctx.preamble.push((scc_sym, fixed_tup));

    for (slot, (def_id, name, _, fspan)) in lam_terms.into_iter().enumerate() {
        let proj = alloc_tuple_get(ctx, scc_sym, slot, fspan);
        let fn_sym = def_sym(def_id);
        ctx.preamble.push((fn_sym, proj));
        let _ = ctx.def_terms.insert(def_id, proj);
        ctx.functions.push((name, def_id, fn_sym));
    }
    Ok(())
}

fn lower_mutual_member(
    ctx: &mut KernelLowerer<'_>,
    def_id: DefId,
    defs: &[DefId],
    rec_fn_sym: SymId,
) -> Result<Option<(DefId, SymId, TermId, Span)>, ElabError> {
    let Some(info) = ctx.func_infos.get(&def_id) else {
        return Ok(None);
    };
    let (name, params, is_method, body_expr, span) = (
        info.name,
        info.params.clone(),
        info.is_method,
        info.body,
        info.span,
    );
    let mark = ctx.sym_undo.len();
    let param_syms = ctx.bind_func_params(&params, is_method);
    let mut body_term = ctx.lower_expr_iter(body_expr)?;
    ctx.rollback_scope(mark);

    let tup_sym = ctx.fresh_sym();
    for (slot, &peer_def) in defs.iter().enumerate().rev() {
        let get = alloc_tuple_get(ctx, tup_sym, slot, span);
        body_term = alloc_let(ctx, def_sym(peer_def), get, body_term, span);
    }
    let rec_var = ctx.arena.alloc_spanned(Term::Var(rec_fn_sym), span);
    let call_rec = alloc_app(ctx, rec_var, Vec::new(), span);
    let wrapped_body = alloc_let(ctx, tup_sym, call_rec, body_term, span);
    let lam = alloc_lam(ctx, param_syms, wrapped_body, span);
    Ok(Some((def_id, name, lam, span)))
}

pub(crate) fn wrap_z_combinator(
    ctx: &mut KernelLowerer<'_>,
    fn_sym: SymId,
    inner_lam: TermId,
    arity: usize,
    span: Span,
) -> TermId {
    let gen_f = alloc_lam(ctx, vec![fn_sym], inner_lam, span);
    apply_z_fixed(ctx, gen_f, Some(arity), span)
}

fn apply_thunk_z(ctx: &mut KernelLowerer<'_>, pack: TermId, span: Span) -> TermId {
    apply_z_fixed(ctx, pack, None, span)
}

fn apply_z_fixed(
    ctx: &mut KernelLowerer<'_>,
    gen_term: TermId,
    arity: Option<usize>,
    span: Span,
) -> TermId {
    let f_sym = ctx.fresh_sym();
    let h1 = z_half(ctx, f_sym, arity, span);
    let h2 = z_half(ctx, f_sym, arity, span);
    let app = alloc_app(ctx, h1, vec![h2], span);
    alloc_let(ctx, f_sym, gen_term, app, span)
}

fn z_half(ctx: &mut KernelLowerer<'_>, f_sym: SymId, arity: Option<usize>, span: Span) -> TermId {
    let x_sym = ctx.fresh_sym();
    let x1 = ctx.arena.alloc_spanned(Term::Var(x_sym), span);
    let x2 = ctx.arena.alloc_spanned(Term::Var(x_sym), span);
    let xx = alloc_app(ctx, x1, vec![x2], span);
    let wrapped = if let Some(n) = arity {
        let arg_syms: Vec<SymId> = (0..n).map(|_| ctx.fresh_sym()).collect();
        let fwd_args: Vec<TermId> = arg_syms
            .iter()
            .map(|&s| ctx.arena.alloc_spanned(Term::Var(s), span))
            .collect();
        let eta_body = alloc_app(ctx, xx, fwd_args, span);
        alloc_lam(ctx, arg_syms, eta_body, span)
    } else {
        alloc_lam(ctx, Vec::new(), xx, span)
    };
    let f_ref = ctx.arena.alloc_spanned(Term::Var(f_sym), span);
    let call_f = alloc_app(ctx, f_ref, vec![wrapped], span);
    alloc_lam(ctx, vec![x_sym], call_f, span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "kernel lambda finisher closes parameter scope, tuple destructuring lets, and Z-combinator"
)]
pub(crate) fn finish_klambda(
    ctx: &mut KernelLowerer<'_>,
    params: Vec<SymId>,
    pat_slots: &[(zed_syntax::ast::PatId, SymId)],
    mark: usize,
    prev_non_tail: u32,
    self_rec_sym: Option<SymId>,
    span: Span,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let raw_body = crate::elab::kernel_bridge_step::pop_term(vals);
    let body = crate::elab::corpus_khelpers::wrap_kparam_pats(ctx, pat_slots, raw_body, span);
    ctx.rollback_scope(mark);
    ctx.non_tail_depth = prev_non_tail;
    let arity = params.len();
    let raw = ctx.arena.alloc_spanned(Term::Lambda { params, body }, span);
    let lam = self_rec_sym.map_or(raw, |sym| wrap_z_combinator(ctx, sym, raw, arity, span));
    vals.push(lam);
    Ok(())
}

#[cfg(test)]
mod d2_unit_cov {
    use zed_intern::Interner;

    #[test]
    fn call_reorder_all_branches_cov() {
        use crate::atom_bubble::AtomBubblePolicy;
        use crate::elab::call_reorder::{
            reorder_bubbles_to_written, reorder_kernel_terms, reorder_zir_coll_args,
            reorder_zir_vals, written_index_for_slot,
        };
        use zed_kernel::TermId;
        use zed_zir::ValueId;
        let (v0, v1, v2) = (ValueId(10), ValueId(20), ValueId(30));
        assert_eq!(reorder_zir_vals(None, vec![v0, v1]), vec![v0, v1]);
        assert_eq!(reorder_zir_vals(Some(&[]), Vec::new()), Vec::new());
        assert_eq!(reorder_zir_vals(Some(&[1, 0]), vec![v0, v1]), vec![v1, v0]);
        assert_eq!(
            reorder_zir_coll_args(None, vec![v0, v1, v2]),
            vec![v0, v1, v2]
        );
        assert_eq!(
            reorder_zir_coll_args(Some(&[1, 0]), vec![v0, v1, v2]),
            vec![v0, v2, v1]
        );
        assert_eq!(written_index_for_slot(None, 2), 2);
        assert_eq!(written_index_for_slot(Some(&[1, 0]), 1), 0);
        let pols = [
            AtomBubblePolicy::None,
            AtomBubblePolicy::AllExcept(Vec::new()),
        ];
        let reord = reorder_bubbles_to_written(Some(&[1, 0]), Some(&pols));
        assert_eq!(
            reord,
            Some(vec![
                AtomBubblePolicy::AllExcept(Vec::new()),
                AtomBubblePolicy::None
            ])
        );
        assert_eq!(reorder_bubbles_to_written(None, Some(&pols)), None);
        assert_eq!(
            reorder_kernel_terms(&[1, 0], vec![TermId(1), TermId(2)]),
            vec![TermId(2), TermId(1)]
        );
    }

    #[test]
    fn r3_plan_flags_combiners_cov() {
        use crate::elab::r3_plan_flags::compute_scan_lower_info;
        use crate::order::SeqOrderFact;
        use crate::scan::CheckedScanPlan;
        use zed_span::FileId;
        use zed_syntax::parse_module;
        use zed_zir::{
            AssociativeCombiner, AtomicCombiner, ScanAlgebraicProof, ScanDirection,
            ScanExecutionStrategy, ScanIdentity, ScanPlan, ScanScalarCarrier, ScanSemiring,
        };

        let mut interner = Interner::new();
        let p_mod = parse_module(FileId(0), "h() -> int = 1;", &mut interner);
        let combiners = [
            (
                AtomicCombiner::AffineLinear {
                    semiring: ScanSemiring::MaxAdd,
                    carrier: ScanScalarCarrier::Int,
                },
                ScanIdentity::IntZero,
            ),
            (
                AtomicCombiner::AffineLinear {
                    semiring: ScanSemiring::MinAdd,
                    carrier: ScanScalarCarrier::Int,
                },
                ScanIdentity::IntZero,
            ),
            (
                AtomicCombiner::AffineLinear {
                    semiring: ScanSemiring::OrAnd,
                    carrier: ScanScalarCarrier::Bool,
                },
                ScanIdentity::IntZero,
            ),
            (
                AtomicCombiner::MatrixAffine {
                    semiring: ScanSemiring::AddMul,
                    carrier: ScanScalarCarrier::Int,
                    dim: 2,
                },
                ScanIdentity::IntZero,
            ),
            (
                AtomicCombiner::FiniteStateMap { states: 4 },
                ScanIdentity::FsmIdentity { states: 4 },
            ),
        ];
        for (atomic, id) in combiners {
            let plan = CheckedScanPlan {
                plan: ScanPlan::new(
                    ScanDirection::Exclusive,
                    AssociativeCombiner::Single(atomic),
                    ScanExecutionStrategy::BlellochParallel,
                    id,
                    ScanAlgebraicProof {
                        associative: true,
                        commutative: true,
                        idempotent: false,
                        has_identity: true,
                        monotone_non_decreasing: false,
                        strictly_increasing: false,
                    },
                ),
                output_order: SeqOrderFact::Unknown,
                refusal: None,
                rationale: String::new(),
                explicit_strategy: false,
            };
            let info = compute_scan_lower_info(&p_mod.arena, &interner, &plan, None, false);
            assert_ne!(info.flags, 0);
        }
    }

    #[test]
    fn block_norm_resolve_post_seq_tail_div_cov() {
        use crate::elab::block_elab::block_norm::resolve_post_seq_tail;
        use crate::elab::block_plan::BlockEnding;
        use zed_span::{FileId, Span};
        use zed_syntax::{
            ast::{Decl, Expr},
            parse_module,
        };
        let mut interner = Interner::new();
        let src = "f(c: bool) -> int { if c { return 1; } else { return 2; } }\ng() -> int { { return 1; } }\nh(c: bool) -> { a: int } { a = 1; if c { return { a: 2 }; } else { return { a: 3 }; } }\nk() -> { a: int } { a = 1; { return { a: 2 }; } }\n";
        let pm = parse_module(FileId(0), src, &mut interner);
        for &did in &pm.top_decls {
            if let Some(Decl::Function { body, .. }) = pm.arena.decl(did)
                && let Some(Expr::Block { tail: Some(t), .. }) = pm.arena.expr(*body)
            {
                let mut end = BlockEnding::Tail(Some(*t));
                let _ = resolve_post_seq_tail(&pm.arena, &mut end, *body, Span::synthetic());
                let mut e2 = BlockEnding::Tail(None);
                assert!(
                    resolve_post_seq_tail(&pm.arena, &mut e2, *body, Span::synthetic()).is_none()
                );
            }
        }
        let (p, r, t) = crate::check_module_source(FileId(0), src, &mut interner);
        let _ = crate::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner);
    }
}
