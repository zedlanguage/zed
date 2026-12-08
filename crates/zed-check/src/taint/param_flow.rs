//! Parameter-dependent callable/holder return flows (`C-B5`), sibling-parameter
//! default evaluation (`O-B6`/`G-B3`), omitted sink-default checking, `Expr::With`
//! field-path peeling, Form-2 block & `Expr::Loop` field collection, interprocedural
//! collection HOF recording (`O-B4`/`G-B5`), and callback return-taint joining (`G-B6`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, CallArg, Decl, Expr, ExprId, InitTarget, Stmt, StmtId,
};

use super::closure_env::ParamFnCallArg;
use super::lattice::{TaintLattice, TaintSet};
use super::param_mask::ParamMask;
use super::path_map::{
    IndexedPathMap, filter_flow_excluded, project_excluded_paths, project_flow_by_path,
};
use super::sink_nested::ExprFlowVal;
use super::sinks::{TaintSinkRule, TaintViolation, TaintViolationKind};
use super::transfer::TaintVal;
use super::{E_TAINT_PARAM_VIOLATION, merge_unique};

/// Reference to parameter `param_idx` (or nested field `src_path` thereof)
/// owned by callable node `owner_nid`, carrying any relative subpaths
/// overwritten by `Expr::With` so overwritten fields never falsely inherit
/// the base parameter's path (`R6-R7-U5`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ParamFlowRef {
    pub(super) owner_nid: u32,
    pub(super) param_idx: usize,
    pub(super) src_path: Vec<SymId>,
    pub(super) excluded_paths: Vec<Vec<SymId>>,
}

/// Call-site-polymorphic summary edge describing how `param_idx`'s value (or
/// nested field `src_path`) flows into the callable's return value (at root
/// when `dst_path` is empty, or under struct/record field `dst_path`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct FnParamRetFlow {
    pub(super) dst_path: Vec<SymId>,
    pub(super) param_idx: usize,
    pub(super) src_path: Vec<SymId>,
    pub(super) excluded_paths: Vec<Vec<SymId>>,
}

/// Local alias derived from an enclosing parameter field path, tracking any
/// relative subpaths overwritten by `with { ... }` so overwritten fields never
/// falsely inherit the base parameter's path.
#[derive(Clone, Debug)]
pub(super) struct ParamPathBind {
    pub(super) pmask: ParamMask,
    pub(super) prefix: Vec<SymId>,
    pub(super) overwritten: Vec<Vec<SymId>>,
}

pub(super) type PathParamMap = IndexedPathMap<ParamFlowRef>;

/// Attaches `child`'s parameter references under `prefix` inside `dst`.
pub(super) fn attach_param_refs_under_path(
    dst: &mut PathParamMap,
    prefix: &[SymId],
    child_direct: &[ParamFlowRef],
    child_fields: &PathParamMap,
) {
    if prefix.is_empty() {
        return;
    }
    if !child_direct.is_empty() {
        dst.merge_one(prefix, child_direct);
    }
    for (sub, refs) in child_fields.iter() {
        let mut full = Vec::with_capacity(prefix.len() + sub.len());
        full.extend_from_slice(prefix);
        full.extend_from_slice(sub);
        dst.merge_one(&full, refs);
    }
}

/// Projects `src`'s direct parameter references by appending `.field` onto each
/// `src_path` (e.g. `h.f` turns `(fn, 0, [])` into `(fn, 0, [f])`), skipping any
/// reference whose `excluded_paths` covers `[field]`, and extracts `field_param_refs`.
pub(super) fn project_param_refs_field(
    src_direct: &[ParamFlowRef],
    src_fields: &PathParamMap,
    field: SymId,
    direct_out: &mut Vec<ParamFlowRef>,
    fields_out: &mut PathParamMap,
) {
    project_param_refs_path(src_direct, src_fields, &[field], direct_out, fields_out);
}

/// Projects `src`'s parameter references by non-empty `path` for pattern destructuring.
pub(super) fn project_param_refs_path(
    src_direct: &[ParamFlowRef],
    src_fields: &PathParamMap,
    path: &[SymId],
    direct_out: &mut Vec<ParamFlowRef>,
    fields_out: &mut PathParamMap,
) {
    if let Some(&first) = path.first() {
        src_fields.for_each_with_first(first, |p, refs| {
            if p == path {
                merge_unique(direct_out, refs);
            } else if p.starts_with(path) {
                fields_out.merge_one(&p[path.len()..], refs);
            }
        });
    }
    for r in src_direct {
        if let Some(rem_excluded) = project_excluded_paths(&r.excluded_paths, path) {
            let mut next = r.clone();
            next.src_path.extend_from_slice(path);
            next.excluded_paths = rem_excluded;
            merge_unique(direct_out, &[next]);
        }
    }
}

/// Applies `flows` (`FnParamRetFlow`) of a callee onto its mapped argument
/// flows `slot_flows` and merges the instantiated result into `out`.
pub(super) fn apply_param_ret_flows(
    flows: &[FnParamRetFlow],
    slot_flows: &[ExprFlowVal],
    out: &mut ExprFlowVal,
) {
    for f in flows {
        let Some(arg_flow) = slot_flows.get(f.param_idx) else {
            continue;
        };
        let mut proj = project_flow_by_path(arg_flow, &f.src_path);
        if !f.excluded_paths.is_empty() {
            filter_flow_excluded(&mut proj, &f.excluded_paths);
        }
        if f.dst_path.is_empty() {
            out.merge_from(&proj);
        } else {
            out.attach_under_path(&f.dst_path, &proj);
        }
    }
}

/// Extracts [`FnParamRetFlow`] entries owned by `fn_nid` from its body's
/// computed [`ExprFlowVal`].
pub(super) fn extract_fn_param_ret_flows(fn_nid: u32, flow: &ExprFlowVal) -> Vec<FnParamRetFlow> {
    let mut out = Vec::new();
    for r in &flow.param_refs {
        if r.owner_nid == fn_nid {
            let entry = FnParamRetFlow {
                dst_path: Vec::new(),
                param_idx: r.param_idx,
                src_path: r.src_path.clone(),
                excluded_paths: r.excluded_paths.clone(),
            };
            merge_unique(&mut out, &[entry]);
        }
    }
    for (dst, refs) in flow.field_param_refs.iter() {
        for r in refs {
            if r.owner_nid == fn_nid {
                let entry = FnParamRetFlow {
                    dst_path: dst.clone(),
                    param_idx: r.param_idx,
                    src_path: r.src_path.clone(),
                    excluded_paths: r.excluded_paths.clone(),
                };
                merge_unique(&mut out, &[entry]);
            }
        }
    }
    out
}

/// Collects exposed Form-2 bindings (`(field_sym, value_expr)`) and explicit
/// `Stmt::Return` expressions from a tail-less block's statements.
pub(super) fn collect_block_exposed_and_returns(
    ast: &AstArena,
    stmts: &[StmtId],
) -> (Vec<(SymId, ExprId)>, Vec<ExprId>) {
    let mut fields = Vec::new();
    let mut returns = Vec::new();
    for &sid in stmts {
        match ast.stmt(sid) {
            Some(Stmt::Return(es)) => returns.extend(es.iter().copied()),
            Some(Stmt::Bind {
                local: false,
                targets,
                value,
                ..
            }) => push_exposed_bind_fields(ast, targets, *value, &mut fields),
            Some(&Stmt::Decl(mut did)) => {
                while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
                    did = *decl;
                }
                if let Some(Decl::Bind {
                    local: false,
                    targets,
                    value,
                    ..
                }) = ast.decl(did)
                {
                    push_exposed_bind_fields(ast, targets, *value, &mut fields);
                }
            }
            _ => {}
        }
    }
    (fields, returns)
}

fn push_exposed_bind_fields(
    ast: &AstArena,
    targets: &[BindTarget],
    value: ExprId,
    out: &mut Vec<(SymId, ExprId)>,
) {
    let tuple_elems = match ast.expr(value) {
        Some(Expr::Tuple(es)) if es.len() == targets.len() => Some(es.as_slice()),
        _ => None,
    };
    for (idx, t) in targets.iter().enumerate() {
        if let BindTarget::Name(sym) = t {
            let v = tuple_elems.map_or(value, |es| es[idx]);
            out.push((*sym, v));
        }
    }
}

/// Iteratively collects state-field initializers/primed updates `(field, expr)`
/// and explicit return/tail expressions from an `Expr::Loop` body without
/// descending into inner loops, lambdas, or nested function declarations.
pub(super) fn collect_loop_flow_fields(
    ast: &AstArena,
    interner: &Interner,
    body: ExprId,
) -> (Vec<(SymId, ExprId)>, Vec<ExprId>) {
    let mut fields = Vec::new();
    let mut roots = Vec::new();
    let mut work = vec![body];
    while let Some(eid) = work.pop() {
        match ast.expr(eid) {
            Some(Expr::Block { stmts, tail }) => {
                if let Some(t) = tail {
                    roots.push(*t);
                }
                for &sid in stmts {
                    step_loop_flow_stmt(ast, interner, sid, &mut fields, &mut roots, &mut work);
                }
            }
            Some(Expr::If {
                then_branch,
                else_branch,
                ..
            }) => {
                work.push(*then_branch);
                if let Some(el) = else_branch {
                    work.push(*el);
                }
            }
            Some(Expr::Match { arms, .. }) => {
                for a in arms {
                    work.push(a.body);
                }
            }
            Some(Expr::Else { expr: inner, arms }) => {
                work.push(*inner);
                for a in arms {
                    work.push(a.body);
                }
            }
            Some(
                Expr::Annotated { expr: inner, .. }
                | Expr::WithFacet { base: inner, .. }
                | Expr::Without { base: inner, .. },
            ) => {
                work.push(*inner);
            }
            _ => {}
        }
    }
    (fields, roots)
}

fn step_loop_flow_stmt(
    ast: &AstArena,
    interner: &Interner,
    sid: StmtId,
    fields: &mut Vec<(SymId, ExprId)>,
    roots: &mut Vec<ExprId>,
    work: &mut Vec<ExprId>,
) {
    match ast.stmt(sid) {
        Some(Stmt::Return(es)) => roots.extend(es.iter().copied()),
        Some(Stmt::Initial { target, value, .. }) => match target {
            InitTarget::Typed { name, .. } => fields.push((*name, *value)),
            InitTarget::Names(vs) => {
                for &v in vs {
                    fields.push((v, *value));
                }
            }
            _ => {}
        },
        Some(Stmt::Bind { targets, value, .. }) => {
            push_primed_targets(interner, targets, *value, fields);
            work.push(*value);
        }
        Some(Stmt::Push { target, value }) => {
            if let Some(base) = primed_base_sym(interner, target.path.first().copied()) {
                fields.push((base, *value));
            }
        }
        Some(Stmt::Expr(e)) => work.push(*e),
        Some(&Stmt::Decl(mut did)) => {
            while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
                did = *decl;
            }
            match ast.decl(did) {
                Some(Decl::Bind { targets, value, .. }) => {
                    push_primed_targets(interner, targets, *value, fields);
                    work.push(*value);
                }
                Some(Decl::Push { target, value }) => {
                    if let Some(base) = primed_base_sym(interner, target.path.first().copied()) {
                        fields.push((base, *value));
                    }
                }
                Some(Decl::Expr(e)) => work.push(*e),
                _ => {}
            }
        }
        _ => {}
    }
}

fn push_primed_targets(
    interner: &Interner,
    targets: &[BindTarget],
    value: ExprId,
    fields: &mut Vec<(SymId, ExprId)>,
) {
    for t in targets {
        if let BindTarget::Name(sym) = t
            && let Some(base) = primed_base_sym(interner, Some(*sym))
        {
            fields.push((base, value));
        }
    }
}

fn primed_base_sym(interner: &Interner, sym: Option<SymId>) -> Option<SymId> {
    let base = interner.resolve(sym?)?.strip_suffix('\'')?;
    interner.get(base)
}

pub(super) fn make_param_sink_violation(
    callee_name: &str,
    param_idx: usize,
    actual: TaintSet,
    arg_span: Span,
    param_span: Span,
    lattice: &TaintLattice,
) -> TaintViolation {
    let actual_str = lattice.format_set(actual);
    let diag = DiagDoc::error(
        E_TAINT_PARAM_VIOLATION,
        arg_span,
        format!(
            "call to `{callee_name}` parameter {param_idx} flows into a clean-only sink and expects `taint(#clean)`, but argument carries `taint({actual_str})`"
        ),
    )
    .with_secondary_label(
        param_span,
        "parameter reaches a clean-only sink inside this callee",
    )
    .with_note("sanitize the argument through a `@sanitizer` function before passing it");
    TaintViolation {
        kind: TaintViolationKind::Param {
            callee_name: callee_name.to_owned(),
            param_idx,
        },
        actual,
        expected_max: TaintSet::CLEAN,
        span: arg_span,
        boundary_span: Some(param_span),
        diag,
    }
}

pub(super) fn map_sink_call_arg_slots(
    rule: &TaintSinkRule,
    interner: &Interner,
    labels: &[Option<SymId>],
    slot_offset: usize,
) -> Vec<usize> {
    let mut claimed_clean: FastHashSet<usize> = FastHashSet::default();
    let mut seen_non_clean_label = false;
    for lbl_opt in labels {
        if let Some(lbl) = lbl_opt.and_then(|s| interner.resolve(s)) {
            if rule.clean_arg_labels.iter().any(|c| c == lbl)
                && let Some(&slot) = rule
                    .clean_arg_slots
                    .iter()
                    .find(|&&s| s >= slot_offset && !claimed_clean.contains(&s))
            {
                claimed_clean.insert(slot);
            } else {
                seen_non_clean_label = true;
            }
        }
    }
    let first_unclaimed_clean = rule
        .clean_arg_slots
        .iter()
        .copied()
        .find(|&s| s >= slot_offset && !claimed_clean.contains(&s));
    let mut out = Vec::with_capacity(labels.len());
    let mut next_pos = slot_offset;
    for (pos, lbl_opt) in labels.iter().enumerate() {
        if lbl_opt.is_some() {
            out.push(pos + slot_offset);
        } else {
            while claimed_clean.contains(&next_pos) {
                next_pos += 1;
            }
            if seen_non_clean_label
                && let Some(clean_slot) = first_unclaimed_clean
                && !rule.demands_clean_arg(next_pos, None)
            {
                out.push(clean_slot);
            } else {
                out.push(next_pos);
            }
            next_pos += 1;
        }
    }
    out
}

pub(super) fn is_collection_cb_pos(
    interner: &Interner,
    mname: &str,
    arg: &CallArg,
    idx: usize,
    last_idx: usize,
) -> bool {
    if let Some(lbl) = arg.label.and_then(|s| interner.resolve(s)) {
        return !matches!(lbl, "init" | "initial" | "acc" | "seed" | "default");
    }
    if matches!(mname, "fold" | "foldl" | "foldr" | "scan") {
        idx == last_idx && idx > 0
    } else {
        true
    }
}

pub(super) fn collection_hof_synth_args(
    mname: &str,
    recv_val: &TaintVal,
    extra_val: &TaintVal,
) -> Vec<ParamFnCallArg> {
    let mk = |v: &TaintVal| ParamFnCallArg {
        label: None,
        param_mask: v.param_mask.clone(),
        taint: v.effective(),
    };
    let elem = TaintVal {
        val: recv_val.val,
        domain: TaintSet::CLEAN,
        secret: recv_val.secret,
        param_mask: recv_val.param_mask.clone(),
        outer: recv_val.outer.clone(),
    };
    match mname {
        "fold" | "foldl" | "scan" => vec![mk(extra_val), mk(&elem), mk(&elem)],
        "foldr" => {
            let joined = elem.join(extra_val);
            vec![mk(&elem), mk(extra_val), mk(&joined)]
        }
        _ => vec![mk(&elem), mk(&elem)],
    }
}
