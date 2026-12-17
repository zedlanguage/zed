//! Closure-converted ZIR lifting for capturing self- and mutually-recursive
//! block-local functions.

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{BindTarget, Decl, ExprId, Param, Stmt};
use zed_types::TypeNode;
use zed_zir::{ApplyTarget, EdgeFact, FuncId, ParamSpec, RegionId, RegionKind, ValueId};

use crate::elab::ElabError;
use crate::elab::lower_closure::{CaptureInputs, compute_lambda_captures_typed};
use crate::elab::lower_expr::lower_expr_iter;
use crate::elab::lower_expr_step::{LowerStep, SavedLambdaEnv, ZirLowerer};
use crate::elab::lower_ty::lower_type_to_edge_fact;
use crate::elab::unwrap_annotated;

pub(super) struct CapturingRecMember {
    pub(super) def_id: DefId,
    pub(super) name: SymId,
    pub(super) params: Vec<Param>,
    pub(super) body: ExprId,
    pub(super) span: Span,
}

struct AllocatedRecMember {
    def_id: DefId,
    name: SymId,
    params: Vec<Param>,
    body: ExprId,
    span: Span,
    fid: FuncId,
    body_rid: RegionId,
    param_vids: Vec<ValueId>,
    param_facts: Vec<EdgeFact>,
    ret_fact: EdgeFact,
    fn_fact: EdgeFact,
}

/// Collects a capturing mutual local-function group sitting at the top of `work`
/// starting from `first`, returning `None` when `first` is non-recursive.
///
/// Runs in strictly `O(|SCC|)` time: non-recursive and purely self-recursive
/// capturing local functions exit after scanning `first.body` once without
/// scanning `work`.
pub(super) fn collect_capturing_rec_group(
    ctx: &ZirLowerer<'_>,
    first: CapturingRecMember,
    work: &[LowerStep],
) -> Option<Vec<CapturingRecMember>> {
    let first_refs = unlowered_capturing_refs(ctx, first.body, first.def_id);
    if first_refs.is_empty() {
        return None;
    }
    let self_rec = first_refs.contains(&first.def_id);
    if first_refs.len() == 1 && self_rec {
        return Some(vec![first]);
    }
    let (candidates, adj) = collect_mutual_candidates(ctx, first, first_refs, work);
    let kept = filter_mutual_scc(candidates, &adj, self_rec);
    (!kept.is_empty()).then_some(kept)
}

fn unlowered_capturing_refs(
    ctx: &ZirLowerer<'_>,
    body: ExprId,
    self_def: DefId,
) -> FastHashSet<DefId> {
    let mut out = FastHashSet::default();
    super::order::visit_expr_def_refs(ctx.ast, ctx.resolved, ctx.typed, body, &mut |d| {
        if d == self_def
            || (ctx.local_fn_params.contains_key(&d) && !ctx.def_values.contains_key(&d))
        {
            out.insert(d);
        }
        true
    });
    out
}

fn collect_mutual_candidates(
    ctx: &ZirLowerer<'_>,
    first: CapturingRecMember,
    first_refs: FastHashSet<DefId>,
    work: &[LowerStep],
) -> (Vec<CapturingRecMember>, Vec<FastHashSet<DefId>>) {
    let mut needed = first_refs.clone();
    needed.remove(&first.def_id);
    let mut seen: FastHashSet<DefId> = [first.def_id].into_iter().collect();
    let mut candidates = vec![first];
    let mut adj = vec![first_refs];

    for step in work.iter().rev() {
        if needed.is_empty() {
            break;
        }
        let LowerStep::ExecStmt(sid) = *step else {
            break;
        };
        let Some(Stmt::Decl(raw)) = ctx.ast.stmt(sid) else {
            break;
        };
        let did = unwrap_annotated(ctx.ast, *raw);
        let Some(Decl::Function {
            name, params, body, ..
        }) = ctx.ast.decl(did)
        else {
            break;
        };
        let Some(def_id) = ctx.resolved.decl_def(did) else {
            break;
        };
        if ctx.def_values.contains_key(&def_id)
            || ctx.func_meta.contains_key(&def_id)
            || !seen.insert(def_id)
        {
            break;
        }
        let span = ctx.ast.decl_span(did).unwrap_or(candidates[0].span);
        let m_refs = unlowered_capturing_refs(ctx, *body, def_id);
        needed.remove(&def_id);
        for &r in &m_refs {
            if !seen.contains(&r) {
                needed.insert(r);
            }
        }
        candidates.push(CapturingRecMember {
            def_id,
            name: *name,
            params: params.clone(),
            body: *body,
            span,
        });
        adj.push(m_refs);
    }
    (candidates, adj)
}

fn filter_mutual_scc(
    candidates: Vec<CapturingRecMember>,
    adj: &[FastHashSet<DefId>],
    self_rec: bool,
) -> Vec<CapturingRecMember> {
    let n = candidates.len();
    let by_def: FastHashMap<DefId, usize> = candidates
        .iter()
        .enumerate()
        .map(|(i, m)| (m.def_id, i))
        .collect();
    let mut fwd = vec![Vec::new(); n];
    let mut rev = vec![Vec::new(); n];
    for (i, refs) in adj.iter().enumerate() {
        for r in refs {
            if let Some(&j) = by_def.get(r)
                && i != j
            {
                fwd[i].push(j);
                rev[j].push(i);
            }
        }
    }
    let reach_fwd = bfs_reach(n, &fwd);
    let reach_rev = bfs_reach(n, &rev);
    let kept: Vec<_> = candidates
        .into_iter()
        .enumerate()
        .filter(|&(i, _)| reach_fwd[i] && reach_rev[i])
        .map(|(_, m)| m)
        .collect();
    if kept.len() >= 2 || (kept.len() == 1 && self_rec) {
        kept
    } else {
        Vec::new()
    }
}

fn bfs_reach(n: usize, graph: &[Vec<usize>]) -> Vec<bool> {
    let mut vis = vec![false; n];
    let mut stack = vec![0usize];
    vis[0] = true;
    while let Some(u) = stack.pop() {
        for &v in &graph[u] {
            if !vis[v] {
                vis[v] = true;
                stack.push(v);
            }
        }
    }
    vis
}

/// Lowers a capturing self-recursive (`len == 1`) or mutually-recursive (`len >= 2`)
/// local-function SCC via closure-converted private ZIR helper functions and
/// wrapper `NodeKind::Lambda` closures (zero RC cycles, full first-class parity).
pub(super) fn lower_capturing_rec_zir_scc(
    ctx: &mut ZirLowerer<'_>,
    members: Vec<CapturingRecMember>,
) -> Result<(), ElabError> {
    let scc_defs: FastHashSet<DefId> = members.iter().map(|m| m.def_id).collect();
    let (cap_this, cap_defs) = collect_shared_outer_captures(ctx, &members, &scc_defs);

    let mut outer_cap_vids = Vec::with_capacity(cap_defs.len() + usize::from(cap_this));
    let mut cap_facts = Vec::with_capacity(outer_cap_vids.capacity());
    if cap_this && let Some(tv) = ctx.this_val {
        outer_cap_vids.push(tv);
        cap_facts.push(value_edge_fact(ctx, tv));
    }
    let mut active_cap_defs = Vec::with_capacity(cap_defs.len());
    for d in cap_defs {
        if let Some(&ov) = ctx.def_values.get(&d) {
            outer_cap_vids.push(ov);
            cap_facts.push(value_edge_fact(ctx, ov));
            active_cap_defs.push(d);
        }
    }

    let mut allocs = Vec::with_capacity(members.len());
    for m in members {
        ctx.local_fn_params.insert(m.def_id, m.params.clone());
        allocs.push(allocate_rec_helper_fn(
            ctx,
            m,
            &cap_facts,
            &active_cap_defs,
            cap_this,
        ));
    }

    for i in 0..allocs.len() {
        lower_rec_helper_body(ctx, &allocs, i, cap_this, &active_cap_defs)?;
    }

    for m in &allocs {
        let outer_lam =
            emit_rec_wrapper_lambda(ctx, ctx.cur_region, m, &outer_cap_vids, &cap_facts, m.span);
        ctx.bind_local(m.def_id, Some(m.name), outer_lam);
    }
    Ok(())
}

fn collect_shared_outer_captures(
    ctx: &mut ZirLowerer<'_>,
    members: &[CapturingRecMember],
    scc_defs: &FastHashSet<DefId>,
) -> (bool, Vec<DefId>) {
    let mut cap_this = false;
    let mut free_set: FastHashSet<DefId> = FastHashSet::default();
    let cap_inputs = CaptureInputs {
        ast: ctx.ast,
        resolved: ctx.resolved,
        binder_defs: &ctx.binder_defs,
        outer_locals: &ctx.def_values,
        outer_scope_syms: &ctx.scope_syms,
        has_this: ctx.this_val.is_some(),
    };
    for m in members {
        let caps = compute_lambda_captures_typed(
            &cap_inputs,
            Some(ctx.typed),
            &m.params,
            m.body,
            &mut ctx.capture_scratch,
        );
        cap_this |= caps.captures_this;
        for d in caps.free_defs {
            if !scc_defs.contains(&d) {
                free_set.insert(d);
            }
        }
    }
    let mut free_defs: Vec<DefId> = free_set.into_iter().collect();
    free_defs.sort_unstable_by_key(|d| d.0);
    (cap_this, free_defs)
}

fn allocate_rec_helper_fn(
    ctx: &mut ZirLowerer<'_>,
    m: CapturingRecMember,
    cap_facts: &[EdgeFact],
    cap_defs: &[DefId],
    cap_this: bool,
) -> AllocatedRecMember {
    let (fn_param_tys, ret_ty) = match ctx
        .typed
        .def_type(m.def_id)
        .and_then(|t| ctx.typed.arena.get(t).cloned())
    {
        Some(TypeNode::Fn { params: ps, ret }) => (ps.to_vec(), ret),
        _ => (Vec::new(), ctx.typed.arena.any),
    };
    let mut specs = Vec::with_capacity(m.params.len() + cap_facts.len());
    let mut param_facts = Vec::with_capacity(m.params.len());
    for (i, p) in m.params.iter().enumerate() {
        let pty = fn_param_tys.get(i).copied().unwrap_or(ctx.typed.arena.any);
        let pf = lower_type_to_edge_fact(&ctx.typed.arena, pty);
        specs.push(ParamSpec::named(p.name, pf.clone()));
        param_facts.push(pf);
    }
    let cap_offset = usize::from(cap_this);
    if cap_this && let Some(tf) = cap_facts.first() {
        specs.push(ParamSpec::new(tf.clone()));
    }
    for (j, &d) in cap_defs.iter().enumerate() {
        let cf = cap_facts
            .get(j + cap_offset)
            .cloned()
            .unwrap_or_else(EdgeFact::unknown);
        specs.push(ParamSpec {
            name: ctx.resolved.def(d).map(|info| info.name),
            fact: cf,
        });
    }
    let ret_fact = lower_type_to_edge_fact(&ctx.typed.arena, ret_ty);
    let fn_fact = ctx.def_fact(m.def_id);
    let (body_rid, param_vids) = ctx.create_region(RegionKind::Function, &specs);
    let fid = ctx.add_function(m.name, body_rid, false, m.span);
    AllocatedRecMember {
        def_id: m.def_id,
        name: m.name,
        params: m.params,
        body: m.body,
        span: m.span,
        fid,
        body_rid,
        param_vids,
        param_facts,
        ret_fact,
        fn_fact,
    }
}

fn lower_rec_helper_body(
    ctx: &mut ZirLowerer<'_>,
    allocs: &[AllocatedRecMember],
    idx: usize,
    cap_this: bool,
    cap_defs: &[DefId],
) -> Result<(), ElabError> {
    let m = &allocs[idx];
    let saved = SavedLambdaEnv {
        region: ctx.cur_region,
        def_values: std::mem::take(&mut ctx.def_values),
        scope_syms: std::mem::take(&mut ctx.scope_syms),
        def_undo: std::mem::take(&mut ctx.def_undo),
        sym_undo: std::mem::take(&mut ctx.sym_undo),
        this_val: ctx.this_val.take(),
        non_tail_depth: std::mem::replace(&mut ctx.non_tail_depth, 0),
    };

    ctx.cur_region = m.body_rid;
    ctx.def_values = FastHashMap::default();
    for (i, p) in m.params.iter().enumerate() {
        if let (Some(&p_def), Some(&p_vid)) =
            (ctx.binder_defs.get(&(p.name, p.span)), m.param_vids.get(i))
        {
            ctx.def_values.insert(p_def, p_vid);
            ctx.scope_syms.insert(p.name, p_def);
        }
    }
    let mut cap_slot = m.params.len();
    let mut inner_cap_vids = Vec::with_capacity(cap_defs.len() + usize::from(cap_this));
    let mut inner_cap_facts = Vec::with_capacity(inner_cap_vids.capacity());
    if cap_this && let Some(&tv) = m.param_vids.get(cap_slot) {
        ctx.this_val = Some(tv);
        inner_cap_vids.push(tv);
        inner_cap_facts.push(value_edge_fact(ctx, tv));
        cap_slot += 1;
    }
    for &d in cap_defs {
        if let Some(&cv) = m.param_vids.get(cap_slot) {
            ctx.def_values.insert(d, cv);
            if let Some(info) = ctx.resolved.def(d) {
                ctx.scope_syms.entry(info.name).or_insert(d);
            }
            inner_cap_vids.push(cv);
            inner_cap_facts.push(value_edge_fact(ctx, cv));
            cap_slot += 1;
        }
    }

    for peer in allocs {
        let self_lam = emit_rec_wrapper_lambda(
            ctx,
            m.body_rid,
            peer,
            &inner_cap_vids,
            &inner_cap_facts,
            m.span,
        );
        ctx.def_values.insert(peer.def_id, self_lam);
        ctx.scope_syms.entry(peer.name).or_insert(peer.def_id);
    }

    let body_res = lower_expr_iter(ctx, m.body);
    ctx.cur_region = saved.region;
    ctx.def_values = saved.def_values;
    ctx.scope_syms = saved.scope_syms;
    ctx.def_undo = saved.def_undo;
    ctx.sym_undo = saved.sym_undo;
    ctx.this_val = saved.this_val;
    ctx.non_tail_depth = saved.non_tail_depth;

    let body_val = body_res?;
    ctx.set_region_results(m.body_rid, &[body_val]);
    Ok(())
}

fn emit_rec_wrapper_lambda(
    ctx: &mut ZirLowerer<'_>,
    parent_rid: RegionId,
    target: &AllocatedRecMember,
    cap_vids: &[ValueId],
    cap_facts: &[EdgeFact],
    span: Span,
) -> ValueId {
    let mut specs = Vec::with_capacity(target.param_facts.len() + cap_facts.len());
    for (p, pf) in target.params.iter().zip(&target.param_facts) {
        specs.push(ParamSpec::named(p.name, pf.clone()));
    }
    for cf in cap_facts {
        specs.push(ParamSpec::new(cf.clone()));
    }
    let (lam_rid, lam_params) = ctx.create_region(RegionKind::Lambda, &specs);
    let call_res = ctx.emit_apply(
        lam_rid,
        ApplyTarget::Direct(target.fid),
        &lam_params,
        &target.ret_fact,
        span,
    );
    ctx.set_region_results(lam_rid, &[call_res]);
    let p_count = u32::try_from(target.params.len()).unwrap_or(u32::MAX);
    ctx.emit_lambda(
        parent_rid,
        lam_rid,
        p_count,
        1,
        cap_vids,
        target.fn_fact.clone(),
        span,
    )
}

fn value_edge_fact(ctx: &ZirLowerer<'_>, vid: ValueId) -> EdgeFact {
    ctx.builder
        .module()
        .edge_fact(vid)
        .cloned()
        .unwrap_or_else(EdgeFact::unknown)
}

/// Handles an un-selected overload or overload-alias `Expr::Name` inside
/// `ZirLowerer`: records unannotated `g = f` alias bindings (whose binder type
/// is an intersection) as zero-cost `Unit` and rejects annotated or escaping
/// multi-arm overload values cleanly.
pub(crate) fn lower_zir_overload_alias(
    ctx: &mut ZirLowerer<'_>,
    span: Span,
    work: &[LowerStep],
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let n = work.len();
    if n >= 2
        && matches!(work[n - 1], LowerStep::PopNonTail)
        && let LowerStep::FinishBindStmt {
            targets,
            span: bspan,
        } = &work[n - 2]
        && let [BindTarget::Name(bsym)] = targets.as_slice()
        && let Some(&target_def) = ctx.binder_defs.get(&(*bsym, *bspan))
        && matches!(
            ctx.typed
                .def_type(target_def)
                .and_then(|t| ctx.typed.arena.get(t)),
            Some(TypeNode::Inter(_) | TypeNode::Fn { .. })
        )
    {
        ctx.overload_alias_defs.insert(target_def);
        let u = ctx.emit_const(
            ctx.cur_region,
            zed_zir::ConstVal::Unit,
            zed_zir::EdgeFact::typed(zed_zir::ZirType::Unit),
            span,
        );
        vals.push(u);
        return Ok(());
    }
    Err(ElabError::UnsupportedExpr {
        kind: "multi-arm overload value",
        span,
    })
}
