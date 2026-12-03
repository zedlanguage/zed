//! Iterative `O(V + E)` value-position occurrence analysis for regular
//! parameterized `.map(Param: f, ...)` eligibility (`design/04-01 §5.3`).

use zed_diag::DiagDoc;
use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_syntax::ast::{
    Decl, DeclId, StructField, Type as AstType, TypeArg, TypeId as AstTypeId, TypeParamDecl,
};
use zed_types::is_finite_type;

use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::ty_lower::lower_type;

use super::E_REC_MAP_INELIGIBLE;
use super::index::{ReceiverTarget, decl_name, decl_type_params};

/// Verified `(param_decl, param_def)` pair targeted by a named `.map` callback.
pub(super) struct MappedParamRef {
    pub(super) param_decl: TypeParamDecl,
    pub(super) param_def: Option<DefId>,
}

/// Checks that every mapped type parameter occurs exclusively in strictly
/// positive value positions across `decl_id` and its cyclic type SCC.
pub(super) fn check_mapped_params_value_positions(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    target: &ReceiverTarget,
    target_def: DefId,
    decl_id: DeclId,
    mapped: &[MappedParamRef],
) -> bool {
    let scc_defs: Vec<DefId> = target
        .scc_idx
        .and_then(|idx| env.rec.type_sccs.get(idx))
        .map_or_else(|| vec![target_def], |scc| scc.members.clone());
    let scc_set: FastHashSet<DefId> = scc_defs.iter().copied().collect();

    for m in mapped {
        let mut tracked_defs: FastHashSet<DefId> = FastHashSet::default();
        if let Some(pdef) = m.param_def {
            tracked_defs.insert(pdef);
        }
        for &mdef in &scc_defs {
            if let Some(&mdecl) = env.rec_fold.index.decl_by_def.get(&mdef) {
                for tp in decl_type_params(inputs.ast, mdecl) {
                    if tp.name == m.param_decl.name
                        && let Some(&pdef) = env.rec_fold.index.tparam_defs.get(&(tp.name, tp.span))
                    {
                        tracked_defs.insert(pdef);
                    }
                }
            }
        }
        if !all_decls_strictly_value_position(
            env,
            inputs,
            &scc_defs,
            decl_id,
            &scc_set,
            m.param_decl.name,
            &tracked_defs,
        ) {
            let pname = inputs.interner.resolve(m.param_decl.name).unwrap_or("?");
            let dname = decl_name(inputs.ast, decl_id)
                .and_then(|s| inputs.interner.resolve(s))
                .unwrap_or("?");
            push_constrained_diag(
                env,
                inputs.interner,
                DiagDoc::error(
                    E_REC_MAP_INELIGIBLE,
                    m.param_decl.span,
                    format!(
                        "type parameter `{pname}` of `{dname}` occurs in a non-value position (key, set, function parameter, or complement) and cannot be mapped with `.map`"
                    ),
                ),
            );
            return false;
        }
    }
    true
}

fn all_decls_strictly_value_position(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    scc_defs: &[DefId],
    primary_decl: DeclId,
    scc_set: &FastHashSet<DefId>,
    param_name: SymId,
    tracked_defs: &FastHashSet<DefId>,
) -> bool {
    let mut work: Vec<AstTypeId> = Vec::new();
    let mut visited: FastHashSet<AstTypeId> = FastHashSet::default();
    let mut decls_to_walk: Vec<DeclId> = scc_defs
        .iter()
        .filter_map(|d| env.rec_fold.index.decl_by_def.get(d).copied())
        .collect();
    if decls_to_walk.is_empty() {
        decls_to_walk.push(primary_decl);
    }
    for did in decls_to_walk {
        push_decl_body_roots(inputs, did, &mut work);
    }
    while let Some(tid) = work.pop() {
        if !visited.insert(tid) {
            continue;
        }
        if !step_value_position_node(
            env,
            inputs,
            tid,
            scc_set,
            param_name,
            tracked_defs,
            &mut work,
        ) {
            return false;
        }
    }
    true
}

fn push_decl_body_roots(inputs: &CheckInputs<'_>, decl_id: DeclId, work: &mut Vec<AstTypeId>) {
    match inputs.ast.decl(decl_id) {
        Some(Decl::TypeAlias { ty, .. }) => work.push(*ty),
        Some(Decl::Struct { fields, .. }) => {
            for f in fields {
                if let StructField::Typed { ty, .. } = f {
                    work.push(*ty);
                }
            }
        }
        _ => {}
    }
}

fn step_value_position_node(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    tid: AstTypeId,
    scc_set: &FastHashSet<DefId>,
    param_name: SymId,
    tracked_defs: &FastHashSet<DefId>,
    work: &mut Vec<AstTypeId>,
) -> bool {
    let Some(ty) = inputs.ast.ty(tid) else {
        return true;
    };
    match ty {
        AstType::Name(_) => true,
        AstType::Or(items) | AstType::Tuple(items) => {
            work.extend(items.iter().copied());
            true
        }
        AstType::Record(fields) => {
            work.extend(fields.iter().map(|f| f.ty));
            true
        }
        AstType::AtomApply { args, .. } => {
            work.extend(args.iter().map(|a| a.ty));
            true
        }
        AstType::Array(elem) => {
            work.push(*elem);
            true
        }
        AstType::Apply { path, args } => check_apply_value_pos(
            env,
            inputs,
            tid,
            path,
            args,
            scc_set,
            param_name,
            tracked_defs,
            work,
        ),
        AstType::Arrow {
            params,
            partial,
            ret,
        } => {
            if params
                .iter()
                .any(|p| subtree_mentions_any(inputs, p.ty, tracked_defs))
            {
                return false;
            }
            if !*partial || params.len() != 1 || !is_ast_key_finite(env, inputs, params[0].ty) {
                return !subtree_mentions_any(inputs, *ret, tracked_defs);
            }
            work.push(*ret);
            true
        }
        AstType::Not(_) | AstType::Diff { .. } | AstType::And(_) | AstType::Range { .. } => {
            !subtree_mentions_any(inputs, tid, tracked_defs)
        }
        _ => true,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "type application value-position check validates recursive regularity and builtin containers"
)]
fn check_apply_value_pos(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    tid: AstTypeId,
    path: &[SymId],
    args: &[TypeArg],
    scc_set: &FastHashSet<DefId>,
    param_name: SymId,
    tracked_defs: &FastHashSet<DefId>,
    work: &mut Vec<AstTypeId>,
) -> bool {
    if let Some(Resolution::Single(def_id)) = inputs.resolved.type_resolution(tid)
        && scc_set.contains(def_id)
    {
        return check_recursive_apply_uniform(env, inputs, *def_id, args, param_name, tracked_defs);
    }
    let head = (path.len() == 1)
        .then(|| inputs.interner.resolve(path[0]))
        .flatten();
    match (head, args) {
        (Some("Vec"), [elem]) => {
            work.push(elem.ty);
            true
        }
        (Some("Map"), [key, val]) => {
            if subtree_mentions_any(inputs, key.ty, tracked_defs) {
                return false;
            }
            work.push(val.ty);
            true
        }
        (Some("Set" | "Range"), _) => !subtree_mentions_any(inputs, tid, tracked_defs),
        _ => !args
            .iter()
            .any(|a| subtree_mentions_any(inputs, a.ty, tracked_defs)),
    }
}

fn check_recursive_apply_uniform(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    callee_def: DefId,
    args: &[TypeArg],
    param_name: SymId,
    tracked_defs: &FastHashSet<DefId>,
) -> bool {
    let tparams = env
        .rec_fold
        .index
        .decl_by_def
        .get(&callee_def)
        .map_or(&[][..], |&decl| decl_type_params(inputs.ast, decl));
    let callee_has_param = tparams.iter().any(|tp| tp.name == param_name);
    let mut bound_same_param = false;
    let mut next_pos = 0usize;
    for arg in args {
        let slot = if let Some(lbl) = arg.name {
            tparams.iter().position(|tp| tp.name == lbl)
        } else {
            let s = next_pos;
            next_pos += 1;
            (s < tparams.len()).then_some(s)
        };
        let is_same_param = slot.is_some_and(|idx| tparams[idx].name == param_name);
        if is_same_param {
            let is_bare_tracked = matches!(
                inputs.resolved.type_resolution(arg.ty),
                Some(Resolution::Single(d)) if tracked_defs.contains(d)
            );
            if !is_bare_tracked {
                return false;
            }
            bound_same_param = true;
        } else if subtree_mentions_any(inputs, arg.ty, tracked_defs) {
            return false;
        }
    }
    !callee_has_param || bound_same_param
}

fn is_ast_key_finite(env: &mut TypeEnv, inputs: &CheckInputs<'_>, key_ty: AstTypeId) -> bool {
    let mark = env.begin_tx();
    let lowered = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, key_ty);
    let finite = is_finite_type(&env.arena, lowered);
    env.rollback_tx(mark);
    finite
}

fn subtree_mentions_any(
    inputs: &CheckInputs<'_>,
    root: AstTypeId,
    tracked_defs: &FastHashSet<DefId>,
) -> bool {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        if let Some(Resolution::Single(def_id)) = inputs.resolved.type_resolution(tid)
            && tracked_defs.contains(def_id)
        {
            return true;
        }
        push_ast_ty_children(inputs, tid, &mut stack);
    }
    false
}

fn push_ast_ty_children(inputs: &CheckInputs<'_>, tid: AstTypeId, work: &mut Vec<AstTypeId>) {
    let Some(ty) = inputs.ast.ty(tid) else {
        return;
    };
    match ty {
        AstType::Apply { args, .. } | AstType::AtomApply { args, .. } => {
            work.extend(args.iter().map(|a| a.ty));
        }
        AstType::Range { base, .. } | AstType::Array(base) | AstType::Not(base) => {
            work.push(*base);
        }
        AstType::Tuple(items) | AstType::And(items) | AstType::Or(items) => {
            work.extend(items.iter().copied());
        }
        AstType::Record(fields) => work.extend(fields.iter().map(|f| f.ty)),
        AstType::Diff { base, without } => {
            work.push(*base);
            work.push(*without);
        }
        AstType::Arrow { params, ret, .. } => {
            work.extend(params.iter().map(|p| p.ty));
            work.push(*ret);
        }
        _ => {}
    }
}
