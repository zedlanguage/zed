//! Strictly iterative `O(|AST| + V + E)` backward `SpecMask` relevance
//! projection (`design/05-02 §2.10(1)`).
//!
//! Computes for every callable `f` the exact parameter set `SpecMask(f)` that
//! can flow (directly, through local/pattern/loop aliases, or transitively
//! across call-graph SCCs) into control-flow guards, compile-time fact/facet
//! queries, type tests, indirect call targets, or callee `SpecMask` slots.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, CallArg, Decl, DeclId, Expr, ExprId, Param};

use crate::ast_walk::{collect_expr_def_refs, push_expr_children, unwrap_decl_id};
use crate::spec::SpecMask;

pub(crate) struct FnParamInfo {
    pub(crate) def: DefId,
    pub(crate) decl: DeclId,
    pub(crate) body: ExprId,
    pub(crate) param_defs: Vec<Option<DefId>>,
    pub(crate) param_names: Vec<SymId>,
}

pub(super) struct MaskBuilder<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) resolved: &'a ResolvedUnit,
    pub(super) binders: FastHashMap<(SymId, Span), DefId>,
    fns: Vec<FnParamInfo>,
    fn_by_def: FastHashMap<DefId, usize>,
    param_index: FastHashMap<(usize, DefId), usize>,
    /// Intra-procedural reverse def-use: `(fn_idx, dst_def) -> [src_defs]`.
    pub(super) local_rev: FastHashMap<(usize, DefId), Vec<DefId>>,
    /// Inter-procedural reverse call-arg flow: `(callee_fn, param_idx) -> [(caller_fn, src_def)]`.
    call_rev: FastHashMap<(usize, usize), Vec<(usize, DefId)>>,
    /// Direct demand seeds `(fn_idx, def_id)`.
    seeds: Vec<(usize, DefId)>,
}

pub(crate) fn index_binders(resolved: &ResolvedUnit) -> FastHashMap<(SymId, Span), DefId> {
    let mut map = FastHashMap::default();
    for (def_id, info) in resolved.defs.iter_enumerated() {
        if matches!(info.kind, DefKind::Value | DefKind::Local | DefKind::Param) {
            map.insert((info.name, info.span), def_id);
        }
    }
    map
}

pub(crate) fn collect_unit_fns(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    binders: &FastHashMap<(SymId, Span), DefId>,
) -> (Vec<FnParamInfo>, FastHashMap<DefId, usize>) {
    let mut fns = Vec::new();
    let mut fn_by_def = FastHashMap::default();
    for &raw_id in top_decls {
        let inner = unwrap_decl_id(ast, raw_id);
        let Some(def) = resolved.decl_def(inner) else {
            continue;
        };
        match ast.decl(inner) {
            Some(Decl::Function { params, body, .. }) => {
                let pdefs = param_def_ids(params, binders, None);
                let pnames = params.iter().map(|p| p.name).collect();
                fn_by_def.insert(def, fns.len());
                fns.push(FnParamInfo {
                    def,
                    decl: inner,
                    body: *body,
                    param_defs: pdefs,
                    param_names: pnames,
                });
            }
            Some(Decl::Method {
                receiver,
                params,
                body,
                ..
            }) => {
                let pdefs = param_def_ids(params, binders, Some(None));
                let mut pnames = Vec::with_capacity(params.len() + 1);
                pnames.push(*receiver);
                pnames.extend(params.iter().map(|p| p.name));
                fn_by_def.insert(def, fns.len());
                fns.push(FnParamInfo {
                    def,
                    decl: inner,
                    body: *body,
                    param_defs: pdefs,
                    param_names: pnames,
                });
            }
            _ => {}
        }
    }
    (fns, fn_by_def)
}

fn param_def_ids(
    params: &[Param],
    binders: &FastHashMap<(SymId, Span), DefId>,
    leading_recv: Option<Option<DefId>>,
) -> Vec<Option<DefId>> {
    let mut out = Vec::with_capacity(params.len() + usize::from(leading_recv.is_some()));
    if let Some(r) = leading_recv {
        out.push(r);
    }
    for p in params {
        out.push(binders.get(&(p.name, p.span)).copied());
    }
    out
}

pub(crate) fn match_arg_param_slot(
    info: &FnParamInfo,
    arg: &CallArg,
    pos_idx: usize,
) -> Option<usize> {
    if let Some(lbl) = arg.label {
        return info.param_names.iter().position(|&n| n == lbl);
    }
    (pos_idx < info.param_names.len()).then_some(pos_idx)
}

pub(super) fn compute_spec_masks(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    _interner: &Interner,
) -> FastHashMap<DefId, SpecMask> {
    let binders = index_binders(resolved);
    let (fns, fn_by_def) = collect_unit_fns(ast, top_decls, resolved, &binders);
    let mut param_index = FastHashMap::default();
    for (fi, info) in fns.iter().enumerate() {
        for (pi, pdef) in info.param_defs.iter().enumerate() {
            if let Some(d) = pdef {
                param_index.insert((fi, *d), pi);
            }
        }
    }
    let mut b = MaskBuilder {
        ast,
        resolved,
        binders,
        fns,
        fn_by_def,
        param_index,
        local_rev: FastHashMap::default(),
        call_rev: FastHashMap::default(),
        seeds: Vec::new(),
    };
    for fi in 0..b.fns.len() {
        b.scan_fn(fi);
    }
    b.solve_masks()
}

impl MaskBuilder<'_> {
    fn scan_fn(&mut self, fi: usize) {
        let body = self.fns[fi].body;
        let mut stack = vec![body];
        let mut refs = Vec::new();
        while let Some(eid) = stack.pop() {
            let Some(expr) = self.ast.expr(eid) else {
                continue;
            };
            self.record_expr_demands(fi, eid, expr, &mut refs);
            if let Expr::Block { stmts, .. } = expr {
                for &sid in stmts {
                    self.record_stmt_flow(fi, sid, &mut refs);
                }
            }
            push_expr_children(self.ast, eid, &mut stack);
        }
    }

    fn record_expr_demands(&mut self, fi: usize, eid: ExprId, expr: &Expr, refs: &mut Vec<DefId>) {
        match expr {
            Expr::If { cond, .. } => self.seed_expr(fi, *cond, refs),
            Expr::Match { scrutinee, arms } => {
                self.seed_expr(fi, *scrutinee, refs);
                for arm in arms {
                    self.record_pat_flow(fi, arm.pat, *scrutinee, refs);
                    if let Some(g) = arm.guard {
                        self.seed_expr(fi, g, refs);
                    }
                }
            }
            Expr::Else { expr: base, arms } => {
                if !arms.is_empty() {
                    self.seed_expr(fi, *base, refs);
                }
                for arm in arms {
                    if let Some(pat) = arm.pat {
                        self.record_pat_flow(fi, pat, *base, refs);
                    }
                }
            }
            Expr::Binary {
                op: BinOp::And | BinOp::Or,
                lhs,
                ..
            } => self.seed_expr(fi, *lhs, refs),
            Expr::Is { expr: e, .. } | Expr::ReadFacet { receiver: e, .. } => {
                self.seed_expr(fi, *e, refs);
            }
            Expr::WithFacet { args, .. } => {
                for arg in args {
                    if let Some(v) = arg.value {
                        self.seed_expr(fi, v, refs);
                    }
                }
            }
            Expr::For { gens, guard, .. } => {
                for g in gens {
                    self.record_targets_flow(fi, &g.binders, g.span, g.iter, refs);
                }
                if let Some(g) = guard {
                    self.seed_expr(fi, *g, refs);
                }
            }
            Expr::Call { callee, args } => self.record_call_flow(fi, eid, *callee, args, refs),
            Expr::MethodCall { receiver, args, .. }
            | Expr::MutMethodCall { receiver, args, .. } => {
                self.record_method_flow(fi, eid, *receiver, args, refs)
            }
            Expr::InfixCall { lhs, rhs, .. } => self.record_infix_flow(fi, eid, *lhs, *rhs, refs),
            _ => {}
        }
    }

    fn record_call_flow(
        &mut self,
        fi: usize,
        call_eid: ExprId,
        callee: ExprId,
        args: &[CallArg],
        refs: &mut Vec<DefId>,
    ) {
        let mut target_fis = Vec::new();
        self.collect_callee_fn_indices(call_eid, Some(callee), &mut target_fis);
        if target_fis.is_empty() {
            // Indirect / higher-order call target (`cb(x)`): callee parameter is relevant.
            if is_non_static_callee(self.resolved, callee) {
                self.seed_expr(fi, callee, refs);
            }
            return;
        }
        for target_fi in target_fis {
            self.wire_call_args(fi, call_eid, target_fi, args, 0, refs);
        }
    }

    fn record_method_flow(
        &mut self,
        fi: usize,
        call_eid: ExprId,
        receiver: ExprId,
        args: &[CallArg],
        refs: &mut Vec<DefId>,
    ) {
        let mut target_fis = Vec::new();
        self.collect_callee_fn_indices(call_eid, None, &mut target_fis);
        if target_fis.is_empty() {
            return;
        }
        for target_fi in target_fis {
            refs.clear();
            collect_expr_def_refs(self.ast, self.resolved, receiver, refs);
            self.call_rev
                .entry((target_fi, 0))
                .or_default()
                .extend(refs.iter().map(|&d| (fi, d)));
            self.wire_call_args(fi, call_eid, target_fi, args, 1, refs);
        }
    }

    fn record_infix_flow(
        &mut self,
        fi: usize,
        call_eid: ExprId,
        lhs: ExprId,
        rhs: ExprId,
        refs: &mut Vec<DefId>,
    ) {
        let mut target_fis = Vec::new();
        self.collect_callee_fn_indices(call_eid, None, &mut target_fis);
        for target_fi in target_fis {
            for (slot, expr) in [(0, lhs), (1, rhs)] {
                refs.clear();
                collect_expr_def_refs(self.ast, self.resolved, expr, refs);
                self.call_rev
                    .entry((target_fi, slot))
                    .or_default()
                    .extend(refs.iter().map(|&d| (fi, d)));
            }
        }
    }

    fn collect_callee_fn_indices(
        &self,
        call_eid: ExprId,
        callee_expr: Option<ExprId>,
        out: &mut Vec<usize>,
    ) {
        let mut defs = Vec::new();
        collect_fn_candidates(self.resolved, call_eid, callee_expr, &mut defs);
        for d in defs {
            if let Some(&tfi) = self.fn_by_def.get(&d) {
                out.push(tfi);
            }
        }
    }

    fn wire_call_args(
        &mut self,
        fi: usize,
        call_eid: ExprId,
        target_fi: usize,
        args: &[CallArg],
        pos_offset: usize,
        refs: &mut Vec<DefId>,
    ) {
        for (idx, arg) in args.iter().enumerate() {
            let Some(slot) = match_arg_param_slot(&self.fns[target_fi], arg, idx + pos_offset)
            else {
                continue;
            };
            refs.clear();
            if let Some(val) = arg.value {
                collect_expr_def_refs(self.ast, self.resolved, val, refs);
            } else if let Some(Resolution::Single(d)) =
                self.resolved.call_arg_pun_resolution(call_eid, idx)
            {
                refs.push(*d);
            }
            if !refs.is_empty() {
                self.call_rev
                    .entry((target_fi, slot))
                    .or_default()
                    .extend(refs.iter().map(|&d| (fi, d)));
            }
        }
    }

    pub(super) fn seed_expr(&mut self, fi: usize, eid: ExprId, refs: &mut Vec<DefId>) {
        refs.clear();
        collect_expr_def_refs(self.ast, self.resolved, eid, refs);
        self.seeds.extend(refs.iter().map(|&d| (fi, d)));
    }

    fn solve_masks(self) -> FastHashMap<DefId, SpecMask> {
        let mut visited: FastHashSet<(usize, DefId)> = FastHashSet::default();
        let mut work: Vec<(usize, DefId)> = Vec::new();
        for item in self.seeds {
            if visited.insert(item) {
                work.push(item);
            }
        }
        let mut mask_params: Vec<Vec<usize>> = vec![Vec::new(); self.fns.len()];
        let mut param_seen: FastHashSet<(usize, usize)> = FastHashSet::default();

        while let Some((fi, def_id)) = work.pop() {
            if let Some(srcs) = self.local_rev.get(&(fi, def_id)) {
                for &src in srcs {
                    if visited.insert((fi, src)) {
                        work.push((fi, src));
                    }
                }
            }
            if let Some(&pi) = self.param_index.get(&(fi, def_id))
                && param_seen.insert((fi, pi))
            {
                mask_params[fi].push(pi);
                if let Some(callers) = self.call_rev.get(&(fi, pi)) {
                    for &(caller_fi, src_def) in callers {
                        if visited.insert((caller_fi, src_def)) {
                            work.push((caller_fi, src_def));
                        }
                    }
                }
            }
        }

        let mut out = FastHashMap::default();
        for (fi, info) in self.fns.iter().enumerate() {
            let mask = SpecMask::from_indices(info.param_names.len(), mask_params[fi].clone());
            out.insert(info.def, mask);
        }
        out
    }
}

fn collect_fn_candidates(
    resolved: &ResolvedUnit,
    call_eid: ExprId,
    callee_expr: Option<ExprId>,
    out: &mut Vec<DefId>,
) {
    let push_res = |res: &Resolution, out: &mut Vec<DefId>| match res {
        Resolution::Single(d) => out.push(*d),
        Resolution::Overload(oid)
        | Resolution::Ufcs {
            candidates: oid, ..
        } => {
            if let Some(os) = resolved.overloads.get(*oid) {
                out.extend(os.candidates.iter().copied());
            }
        }
        _ => {}
    };
    if let Some(res) = resolved.expr_resolution(call_eid) {
        push_res(res, out);
    }
    if out.is_empty()
        && let Some(ce) = callee_expr
        && let Some(res) = resolved.expr_resolution(ce)
    {
        push_res(res, out);
    }
}

pub(crate) fn resolve_direct_fn(
    resolved: &ResolvedUnit,
    call_eid: ExprId,
    callee_expr: Option<ExprId>,
) -> Option<DefId> {
    if let Some(Resolution::Single(d)) = resolved.expr_resolution(call_eid) {
        return Some(*d);
    }
    if let Some(ce) = callee_expr
        && let Some(Resolution::Single(d)) = resolved.expr_resolution(ce)
    {
        return Some(*d);
    }
    None
}

fn is_non_static_callee(resolved: &ResolvedUnit, callee: ExprId) -> bool {
    match resolved.expr_resolution(callee) {
        Some(Resolution::Single(d)) => resolved
            .defs
            .get(*d)
            .is_some_and(|i| matches!(i.kind, DefKind::Param | DefKind::Local)),
        _ => false,
    }
}
