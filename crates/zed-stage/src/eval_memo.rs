//! Cross-call-site `(DefId, args_hash)` call memoization (`CallMemo`) and
//! transitive-dependency staged evaluation driver (`eval_cached_expr`).

use std::collections::VecDeque;

use zed_check::CheckInputs;
use zed_check::cone::KnownFacts;
use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::Interner;
use zed_resolve::{DefId, DefKind, ResolvedUnit};
use zed_syntax::ast::{AstArena, Decl, ExprId};
use zed_zir::ConstVal;

use crate::StageLimits;
use crate::ast_walk::collect_expr_def_refs;
use crate::eval_cache::{PeCache, hash_def_identity, hash_opt_const};
use crate::eval_r1::{EvalCtx, PeEvalOutcome, PureFnTable, eval_r1_expr_inner};

/// Cross-call-site `(DefId, args_hash)` memoization state threaded through
/// staged pure evaluation.
pub(crate) struct CallMemo<'a> {
    cache: &'a mut PeCache,
    limits: StageLimits,
    env_digests: FastHashMap<DefId, Digest>,
}

impl<'a> CallMemo<'a> {
    pub(crate) fn new(cache: &'a mut PeCache, limits: StageLimits) -> Self {
        Self {
            cache,
            limits,
            env_digests: FastHashMap::default(),
        }
    }

    pub(crate) fn lookup_call(
        &mut self,
        ctx: &EvalCtx<'_>,
        callee: DefId,
        args: &[ConstVal],
    ) -> (Digest, Option<ConstVal>) {
        let env_digest = *self.env_digests.entry(callee).or_insert_with(|| {
            compute_callee_env_digest(
                ctx.ast,
                ctx.resolved,
                ctx.interner,
                ctx.known_consts,
                ctx.pure_fns,
                callee,
            )
        });
        let callee_name = ctx
            .resolved
            .defs
            .get(callee)
            .and_then(|info| ctx.interner.resolve(info.name));
        let key = PeCache::key_for_staged_call(
            callee,
            callee_name,
            args,
            env_digest,
            self.limits,
            ctx.interner,
        );
        let hit = match self.cache.get(&key) {
            Some(PeEvalOutcome::Evaluated(val)) => Some(val),
            _ => None,
        };
        (key, hit)
    }

    pub(crate) fn store_call(&mut self, key: Digest, val: &ConstVal) {
        self.cache
            .insert(key, PeEvalOutcome::Evaluated(val.clone()));
    }
}

/// Evaluates a pure R1 expression `root` iteratively against settled top-level
/// `known_consts` and `pure_fns`, strictly metered by `limits`.
#[must_use]
pub fn eval_r1_expr(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    root: ExprId,
    known_consts: &FastHashMap<DefId, ConstVal>,
    pure_fns: &PureFnTable,
    limits: StageLimits,
) -> PeEvalOutcome {
    eval_r1_expr_inner(
        ast,
        resolved,
        interner,
        root,
        known_consts,
        pure_fns,
        limits,
        None,
    )
}

/// Evaluates a pure R1 expression `root` iteratively with cross-call-site
/// `(DefId, args_hash)` memoization in `pe_cache`, strictly metered by `limits`.
#[expect(
    clippy::too_many_arguments,
    reason = "staged cached evaluation threads AST, resolution, interner, root expr, known consts, pure table, limits, and cache"
)]
#[must_use]
pub fn eval_r1_expr_with_cache(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    root: ExprId,
    known_consts: &FastHashMap<DefId, ConstVal>,
    pure_fns: &PureFnTable,
    limits: StageLimits,
    pe_cache: &mut PeCache,
) -> PeEvalOutcome {
    let mut memo = CallMemo::new(pe_cache, limits);
    eval_r1_expr_inner(
        ast,
        resolved,
        interner,
        root,
        known_consts,
        pure_fns,
        limits,
        Some(&mut memo),
    )
}

fn collect_transitive_refs(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    active_pure_fns: &PureFnTable,
    seeds: impl IntoIterator<Item = DefId>,
) -> Vec<DefId> {
    let mut visited_defs: FastHashSet<DefId> = FastHashSet::default();
    let mut queue: VecDeque<DefId> = VecDeque::new();
    for d in seeds {
        if visited_defs.insert(d) {
            queue.push_back(d);
        }
    }
    let mut all_refs: Vec<DefId> = Vec::new();
    while let Some(d) = queue.pop_front() {
        all_refs.push(d);
        if let Some((decl_id, _, body)) = active_pure_fns.funcs.get(&d) {
            let mut sub_refs = Vec::new();
            collect_expr_def_refs(ast, resolved, *body, &mut sub_refs);
            if let Some(Decl::Function { params, .. } | Decl::Method { params, .. }) =
                ast.decl(*decl_id)
            {
                for def_e in params.iter().filter_map(|p| p.default) {
                    collect_expr_def_refs(ast, resolved, def_e, &mut sub_refs);
                }
            }
            for sd in sub_refs {
                if visited_defs.insert(sd) {
                    queue.push_back(sd);
                }
            }
        }
    }
    all_refs.sort_unstable();
    all_refs
}

fn compute_callee_env_digest(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    known_consts: &FastHashMap<DefId, ConstVal>,
    active_pure_fns: &PureFnTable,
    callee: DefId,
) -> Digest {
    let all_refs = collect_transitive_refs(ast, resolved, active_pure_fns, [callee]);
    let mut h = Hasher::new(Domain::Value);
    h.write_tag(0x45);
    for d in all_refs {
        let info = resolved.defs.get(d);
        let name = info.and_then(|i| interner.resolve(i.name));
        match info.map(|i| i.kind) {
            Some(DefKind::Value) => {
                h.write_tag(1);
                hash_def_identity(&mut h, d, name);
                hash_opt_const(&mut h, known_consts.get(&d), interner);
            }
            Some(DefKind::Func | DefKind::Method { .. }) => {
                h.write_tag(2);
                hash_def_identity(&mut h, d, name);
                h.write_bool(active_pure_fns.funcs.contains_key(&d));
                hash_opt_const(&mut h, active_pure_fns.settled_zero_arg.get(&d), interner);
            }
            _ => {}
        }
    }
    h.finish()
}

/// Evaluates `expr` via `pe_cache` using direct and transitive settled `known`
/// constants, `active_pure_fns` state, and configured `limits`.
pub(crate) fn eval_cached_expr(
    inputs: &CheckInputs<'_>,
    known: &KnownFacts,
    active_pure_fns: &PureFnTable,
    limits: StageLimits,
    pe_cache: &mut PeCache,
    expr: ExprId,
) -> PeEvalOutcome {
    let mut direct_refs = Vec::new();
    collect_expr_def_refs(inputs.ast, inputs.resolved, expr, &mut direct_refs);
    let all_refs =
        collect_transitive_refs(inputs.ast, inputs.resolved, active_pure_fns, direct_refs);
    let name_of = |d: DefId| {
        inputs
            .resolved
            .defs
            .get(d)
            .and_then(|info| inputs.interner.resolve(info.name))
    };
    let mut deps: Vec<(DefId, Option<&str>, Option<&ConstVal>)> = Vec::new();
    let mut callees: Vec<(DefId, Option<&str>, bool, Option<&ConstVal>)> = Vec::new();
    for d in all_refs {
        let kind = inputs.resolved.defs.get(d).map(|info| info.kind);
        if matches!(kind, Some(DefKind::Value)) {
            deps.push((d, name_of(d), known.const_defs.get(&d)));
        } else if matches!(kind, Some(DefKind::Func | DefKind::Method { .. })) {
            callees.push((
                d,
                name_of(d),
                active_pure_fns.funcs.contains_key(&d),
                active_pure_fns.settled_zero_arg.get(&d),
            ));
        }
    }
    let key = PeCache::key_for_staged_eval(expr, &deps, &callees, limits, inputs.interner);
    if let Some(cached) = pe_cache.get(&key) {
        return cached;
    }
    let outcome = eval_r1_expr_with_cache(
        inputs.ast,
        inputs.resolved,
        inputs.interner,
        expr,
        &known.const_defs,
        active_pure_fns,
        limits,
        pe_cache,
    );
    pe_cache.insert(key, outcome.clone());
    outcome
}
