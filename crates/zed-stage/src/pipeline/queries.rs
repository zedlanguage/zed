//! Stage-only surface residual queries and runtime escape checks.
#![forbid(unsafe_code)]

use std::borrow::Cow;

use zed_check::TypedUnit;
use zed_check::introspect::{
    CallableOperand, E_INTROSPECT_DECL_REQUIRED, E_INTROSPECT_STAGE_VIOLATION, EvalStage,
};
use zed_diag::DiagDoc;
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ParseOutput;
use zed_syntax::ast::{BindTarget, Decl, DeclId, Expr, ExprId};

use crate::interleave::query_staged_callable_residual;
use crate::{CanonicalSpecId, MixResidualCache, StagedUnit};

fn query(parsed: &ParseOutput, decl: DeclId, facet: SymId) -> Option<(ExprId, ExprId)> {
    let value = match parsed.arena.decl(decl)? {
        Decl::Expr(value) => *value,
        Decl::Bind {
            targets,
            ty: None,
            value,
            ..
        } if matches!(targets.as_slice(), [BindTarget::Name(_)]) => *value,
        _ => return None,
    };
    match parsed.arena.expr(value)? {
        Expr::ReadFacet {
            receiver,
            facet: read,
        } if *read == facet => Some((value, *receiver)),
        _ => None,
    }
}

pub(crate) fn runtime_declarations<'a>(
    parsed: &'a ParseOutput,
    interner: &Interner,
) -> Cow<'a, [DeclId]> {
    let Some(facet) = interner.get("residual") else {
        return Cow::Borrowed(&parsed.top_decls);
    };
    Cow::Owned(
        parsed
            .top_decls
            .iter()
            .copied()
            .filter(|&d| query(parsed, d, facet).is_none())
            .collect(),
    )
}

pub(super) fn audit(
    parsed: &ParseOutput,
    resolved: &ResolvedUnit,
    typed: &mut TypedUnit,
    interner: &Interner,
    dead: &[ExprId],
) {
    let Some(facet) = interner.get("residual") else {
        return;
    };
    let mut queries = FastHashSet::default();
    let mut bindings = FastHashSet::default();
    for &d in &parsed.top_decls {
        if let Some((read, _)) = query(parsed, d, facet) {
            queries.insert(read);
            bindings.extend(resolved.decl_def(d));
        }
    }
    let mut pruned = FastHashSet::default();
    let mut stack = dead.to_vec();
    while let Some(id) = stack.pop() {
        if pruned.insert(id) {
            crate::ast_walk::push_expr_children(&parsed.arena, id, &mut stack);
        }
    }
    let mut refs = Vec::new();
    for raw in 0..parsed.arena.expr_count() {
        let id = ExprId(raw as u32);
        if pruned.contains(&id) {
            continue;
        }
        let span = parsed.arena.expr_span(id).unwrap_or_else(Span::synthetic);
        if let Some(Expr::ReadFacet {
            receiver,
            facet: read,
        }) = parsed.arena.expr(id)
            && *read == facet
        {
            if declared_func(resolved, *receiver).is_none() {
                typed.diags.push(DiagDoc::error(
                    E_INTROSPECT_DECL_REQUIRED,
                    span,
                    "residual introspection requires a declared callable",
                ));
            } else if !queries.contains(&id) {
                typed.diags.push(DiagDoc::error(
                    E_INTROSPECT_STAGE_VIOLATION,
                    span,
                    "residual introspection requires a compile-time context",
                ));
            }
        } else if !bindings.is_empty() {
            refs.clear();
            crate::ast_walk::collect_resolution_defs(resolved, id, &mut refs);
            crate::ast_walk::collect_pun_defs(&parsed.arena, resolved, id, &mut refs);
            if !refs.iter().any(|def| bindings.contains(def)) {
                continue;
            }
            typed.diags.push(DiagDoc::error(
                E_INTROSPECT_STAGE_VIOLATION,
                span,
                "a residual graph cannot escape into a runtime expression",
            ));
        }
    }
}

fn declared_func(resolved: &ResolvedUnit, receiver: ExprId) -> Option<DefId> {
    let Resolution::Single(def) = resolved.expr_resolution(receiver)? else {
        return None;
    };
    matches!(
        resolved.defs.get(*def)?.kind,
        DefKind::Func | DefKind::Method { .. }
    )
    .then_some(*def)
}

pub(super) fn protected_callables(
    interner: &Interner,
    bta: &crate::bta::BtaSummary,
    seeds: &crate::bta::BtaSeeds,
) -> FastHashSet<DefId> {
    let mut protected = FastHashSet::default();
    if interner.get("residual").is_some() {
        for (&fid, &def) in &seeds.func_defs {
            if bta
                .func_summary(fid)
                .is_some_and(|f| f.introduces_secret || f.introduces_untrusted)
                || seeds.cryptosafe_funcs.contains(&fid)
            {
                protected.insert(def);
            }
        }
        for (fid, _) in seeds.secret_params.iter().chain(&seeds.untrusted_params) {
            protected.extend(seeds.func_defs.get(fid).copied());
        }
    }
    protected
}

pub(super) fn publish(
    unit: &mut StagedUnit,
    interner: &Interner,
    cache: &MixResidualCache,
    protected: Option<&FastHashSet<DefId>>,
) {
    let (Some(facet), Some(elab), Some(residual)) =
        (interner.get("residual"), &unit.elaborated, &unit.residual)
    else {
        return;
    };
    for &d in &unit.parsed.top_decls {
        let Some((read, receiver)) = query(&unit.parsed, d, facet) else {
            continue;
        };
        let Some(def) = declared_func(&unit.resolved, receiver) else {
            continue;
        };
        let span = unit
            .parsed
            .arena
            .expr_span(read)
            .unwrap_or_else(Span::synthetic);
        if protected.is_none_or(|set| set.contains(&def)) {
            unit.typed.diags.push(DiagDoc::error(
                E_INTROSPECT_STAGE_VIOLATION,
                span,
                "residual introspection cannot expose a protected or unverified callable",
            ));
            continue;
        }
        let fid = unit
            .spec_dedup
            .zir_func(CanonicalSpecId::Base(def))
            .or_else(|| {
                elab.func_ids
                    .get(def)
                    .and_then(|&f| residual.tree_shake_stats.remapped_func(f))
            });
        let Some((func_id, f)) =
            fid.and_then(|id| residual.residual_module.funcs.get(id).map(|f| (id, f)))
        else {
            unit.typed.diags.push(DiagDoc::error(
                E_INTROSPECT_STAGE_VIOLATION,
                span,
                "queried callable has no residual body",
            ));
            continue;
        };
        let operand = CallableOperand::DeclaredFn {
            func_id,
            body: f.body,
            name: interner.resolve_or_empty(f.name).to_owned(),
        };
        match query_staged_callable_residual(
            unit,
            &operand,
            None,
            EvalStage::CompileTime,
            span,
            Some(cache),
            interner,
        ) {
            Ok(view) => unit.staging.residual_views.push(view),
            Err(e) => unit.typed.diags.push(DiagDoc::error(
                E_INTROSPECT_STAGE_VIOLATION,
                span,
                e.to_string(),
            )),
        }
    }
}

/// Finalizes uniform four-form branch rules and shapes on a DAG-split `Expr::If` join node.
pub(crate) fn finalize_staged_if_join_blocks(
    env: &mut zed_check::TypeEnv,
    inputs: &zed_check::CheckInputs<'_>,
    info: &crate::dag_build::IfJoinInfo,
    joined: zed_types::TypeId,
    pruned_if_arms: &zed_hash::FastHashMap<ExprId, bool>,
) {
    env.set_expr_type(info.if_expr, joined);
    for &blk in &info.wrapper_blocks {
        env.set_expr_type(blk, joined);
    }
    let Some(zed_syntax::ast::Expr::If {
        then_branch,
        else_branch,
        ..
    }) = inputs.ast.expr(info.if_expr)
    else {
        return;
    };
    let pruned = pruned_if_arms.get(&info.if_expr).copied();
    zed_check::block_check::finalize_staged_if_uniform(
        env,
        inputs,
        info.if_expr,
        *then_branch,
        *else_branch,
        &info.wrapper_blocks,
        pruned,
    );
    zed_check::arrow_names::propagate_staged_if_shape(
        env,
        inputs,
        info.if_expr,
        *then_branch,
        *else_branch,
        &info.wrapper_blocks,
        pruned,
    );
}

#[cfg(test)]
mod tests {
    use zed_span::FileId;
    use zed_zir::{FuncId, RegionId};

    use super::*;
    use crate::{StageLimits, compile_unit_interleaved};

    #[test]
    fn queries_defensive_publish_and_dead_dedup_edges() {
        let mut interner = Interner::new();
        let mut unit = compile_unit_interleaved(
            FileId(0),
            "k = 1;\nf(x: int) -> int = x + 1;\nview = f::residual;\n",
            &mut interner,
            StageLimits::default(),
        )
        .expect("stage unit");
        let facet = interner.get("residual").expect("residual symbol");
        assert!(query(&unit.parsed, DeclId(u32::MAX), facet).is_none());
        assert!(declared_func(&unit.resolved, ExprId(u32::MAX)).is_none());
        assert!(unit.parsed.arena.expr_count() > 0);
        audit(
            &unit.parsed,
            &unit.resolved,
            &mut unit.typed,
            &interner,
            &[ExprId(0), ExprId(0)],
        );
        let res = unit.residual.as_mut().expect("residual");
        let func = res.residual_module.funcs.get_mut(FuncId(0)).expect("func");
        func.body = RegionId(u32::MAX - 1);
        let cache = MixResidualCache::default();
        publish(&mut unit, &interner, &cache, None);
        publish(&mut unit, &interner, &cache, Some(&FastHashSet::default()));
        if let Some(res) = unit.residual.as_mut() {
            res.residual_module.funcs = zed_ds::Arena::new();
            publish(&mut unit, &interner, &cache, Some(&FastHashSet::default()));
        }
        assert!(
            unit.typed
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code.0 == E_INTROSPECT_STAGE_VIOLATION)
        );
        let mut non_fn = compile_unit_interleaved(
            FileId(1),
            "k = 1;\nv = k::residual;\n",
            &mut interner,
            StageLimits::default(),
        )
        .expect("stage non-fn unit");
        non_fn.elaborated = unit.elaborated.take();
        non_fn.residual = unit.residual.take();
        publish(
            &mut non_fn,
            &interner,
            &cache,
            Some(&FastHashSet::default()),
        );
        assert!(non_fn.staging.residual_views.is_empty());
        let expr_unit = compile_unit_interleaved(
            FileId(2),
            "f(x: int) -> int = x + 1;
f::residual;
",
            &mut interner,
            StageLimits::default(),
        )
        .expect("stage expr decl");
        assert!(
            expr_unit
                .parsed
                .top_decls
                .iter()
                .any(|&d| query(&expr_unit.parsed, d, facet).is_some())
        );
        assert!(declared_func(&expr_unit.resolved, ExprId(u32::MAX - 1)).is_none());
        let mut rt_unit = compile_unit_interleaved(
            FileId(3),
            "f(x: int) -> int = x + 1;
g = f::residual;
h(x: int) -> int = { u = g; r = f::residual; x };
",
            &mut interner,
            StageLimits::default(),
        )
        .expect("stage rt");
        assert!(
            rt_unit
                .typed
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code.0 == E_INTROSPECT_STAGE_VIOLATION)
        );
        rt_unit.typed.diags = zed_diag::DiagBag::new();
    }
}
