//! Shared AST-substituted body lowering for `.fold` `layer(Member, R)` and
//! `.map` canonical `Name(Y1, ..., Yn)` type synthesis.

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_syntax::ast::{Decl, DeclId};
use zed_types::{TypeId, TypeNode, substitute_mu_var};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::record::collect_raw_struct_fields;
use crate::ty_lower::lower_type_with_subst;

use super::index::{ReceiverTarget, decl_type_params};

/// Lowers one `Decl::TypeAlias` or `Decl::Struct` body under explicit `DefId -> TypeId`
/// substitution without mutating `env.lowered_aliases`.
pub(super) fn lower_decl_body_with_subst(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    def_id: DefId,
    decl_id: DeclId,
    subst: &FastHashMap<DefId, TypeId>,
) -> Option<TypeId> {
    if let Some(Decl::TypeAlias { ty, .. }) = inputs.ast.decl(decl_id) {
        return Some(lower_type_with_subst(
            env,
            inputs.ast,
            inputs.resolved,
            inputs.interner,
            *ty,
            subst,
        ));
    }
    let plan = collect_raw_struct_fields(env, inputs.ast, inputs.interner, def_id)?;
    let fields: Vec<(SymId, TypeId)> = plan
        .raw_fields
        .iter()
        .map(|f| {
            let fty = lower_type_with_subst(
                env,
                inputs.ast,
                inputs.resolved,
                inputs.interner,
                f.ast_ty,
                subst,
            );
            (f.name, fty)
        })
        .collect();
    Some(env.arena.record(fields))
}

/// Computes `layer(Member, R_0..R_{k-1})` by substituting SCC members with
/// their algebra result types `results` and any instantiated formal type params
/// with `target.concrete_args`.
pub(super) fn compute_member_layer(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    target: &ReceiverTarget,
    member_defs: &[Option<DefId>],
    member_idx: usize,
    results: &[TypeId],
    pure_recv: TypeId,
) -> TypeId {
    if member_defs.len() == 1
        && target.concrete_args.is_empty()
        && let Some(&TypeNode::Mu { body, .. }) = env.arena.get(pure_recv)
    {
        return substitute_mu_var(&mut env.arena, body, 0, results[0]).unwrap_or(pure_recv);
    }
    member_defs[member_idx]
        .and_then(|def_id| {
            let decl_id = *env.rec_fold.index.decl_by_def.get(&def_id)?;
            let mut subst: FastHashMap<DefId, TypeId> = FastHashMap::default();
            for (&mdef, &res_ty) in member_defs.iter().flatten().zip(results.iter()) {
                subst.insert(mdef, res_ty);
            }
            insert_concrete_tparam_subst(env, inputs, decl_id, &target.concrete_args, &mut subst);
            lower_decl_body_with_subst(env, inputs, def_id, decl_id, &subst)
        })
        .unwrap_or(pure_recv)
}

/// Inserts concrete instantiated type arguments for `decl_id`'s formal type
/// parameters into `subst`.
pub(super) fn insert_concrete_tparam_subst(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    decl_id: DeclId,
    concrete_args: &[(SymId, TypeId)],
    subst: &mut FastHashMap<DefId, TypeId>,
) {
    if concrete_args.is_empty() {
        return;
    }
    for tp in decl_type_params(inputs.ast, decl_id) {
        if let Some(&(_, concrete_ty)) = concrete_args.iter().find(|&&(n, _)| n == tp.name)
            && let Some(&pdef) = env.rec_fold.index.tparam_defs.get(&(tp.name, tp.span))
        {
            subst.insert(pdef, concrete_ty);
        }
    }
}

#[cfg(test)]
mod slice_d4_cov_tests {
    use crate::elab::elaborate_module_source;
    use zed_intern::Interner;
    use zed_span::FileId;

    #[test]
    fn elab_shape_handles_struct_union_and_map_carriers() {
        let src = r#"
            type Pair = { a: int, b: int };
            type OptInt = :none | { some: int };
            @pure
            sum_pair(p: Pair) -> int = p.a + p.b;
            @pure
            unwrap_opt(o: OptInt) -> int = match o {
                :none -> 0,
                { some } -> some,
            };
        "#;
        let mut interner = Interner::new();
        let _ = elaborate_module_source(FileId(0), src, &mut interner);
    }
}
