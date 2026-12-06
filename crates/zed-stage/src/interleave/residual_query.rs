//! Compile-time `f::residual` introspection wiring [`ResidualZir`],
//! [`SpecDedupTable`], and [`MixResidualCache`] into
//! [`zed_check::introspect::read_callable_residual`] while enforcing the
//! normative `#hint` ceiling (`design/05-02 §2.7, §3.7`, `design/04-06 §8.1`).

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_check::introspect::{
    CallableOperand, DeclRefMeta, E_INTROSPECT_STAGE_VIOLATION, EvalStage, IntrospectStage,
    ZirView, read_callable_residual,
};
use zed_diag::DiagDoc;
use zed_ds::Id;
use zed_hash::{Digest, FastHashSet};
use zed_intern::Interner;
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ParseOutput;
use zed_syntax::ast::Expr;
use zed_types::TypeId;
use zed_zir::{FuncId, RegionId, alpha_hash_module};

use crate::bta::{BtaSummary, HintEscape, HintEscapeKind, HintFacetKind, scan_shape_triggers};
use crate::memo::{MixL1Key, MixResidualCache};
use crate::residual::{ResidualZir, StageTag};
use crate::residual_topo::push_child_regions;
use crate::spec::SpecKey;
use crate::spec_dedup::{CanonicalSpecHash, CanonicalSpecId, SpecDedupTable};
use crate::{BindingTime, StagedUnit};

/// Fail-closed errors returned when querying or validating `f::residual`.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ResidualQueryError {
    /// Declaration restriction (`E_INTROSPECT_DECL_REQUIRED`) or compile-time
    /// `#hint` stage ceiling (`E_INTROSPECT_STAGE_VIOLATION`) violated.
    #[error("residual introspection check failed: {}", .0.headline)]
    Introspect(Box<DiagDoc>),
    /// Compilation unit has no elaborated [`ResidualZir`].
    #[error("residual ZIR artifact is unavailable for introspection")]
    MissingResidualModule,
    /// Target function handle is absent from [`ResidualZir::residual_module`].
    #[error("residual function {func_id:?} not found in ResidualZir")]
    MissingResidualFunc {
        /// Missing function handle.
        func_id: FuncId,
    },
    /// Target region handle is absent from [`ResidualZir::residual_module`].
    #[error("residual body region {region:?} not found in ResidualZir")]
    MissingResidualRegion {
        /// Missing region handle.
        region: RegionId,
    },
    /// Requested Level-1 [`SpecKey`] was not present in [`SpecDedupTable`].
    #[error("specialization key {0:?} not registered in SpecDedupTable")]
    UnknownSpecKey(SpecKey),
    /// BTA detected an `is_hint` residual value escaping to dynamic runtime.
    #[error("f::residual hint escaped compile-time ceiling ({} escape(s))", escapes.len())]
    HintCeilingEscape {
        /// Concrete BTA escape records.
        escapes: Vec<HintEscape>,
    },
    /// Supplied [`BtaSummary`] value table did not match `residual_module.values.len()`.
    #[error(
        "BTA summary value count ({bta_values}) does not match ResidualZir value count ({module_values})"
    )]
    BtaModuleMismatch {
        /// Number of value entries in the supplied [`BtaSummary`].
        bta_values: usize,
        /// Number of values in [`ResidualZir::residual_module`].
        module_values: usize,
    },
}

/// Immutable context binding [`ResidualZir`], [`SpecDedupTable`],
/// [`MixResidualCache`], and optional [`BtaSummary`] for `f::residual` queries.
pub struct ResidualQueryContext<'a> {
    /// Post-`mix` / post-deduplication residual ZIR artifact.
    pub residual: &'a ResidualZir,
    /// Optional Level-2 canonical specialization deduplication table.
    pub spec_dedup: Option<&'a SpecDedupTable>,
    /// Optional content-addressed `mix` cache for `O(1)` L1/L2 hit checks.
    pub mix_cache: Option<&'a MixResidualCache>,
    /// Optional BTA summary for hint-escape cross-checking.
    pub bta: Option<&'a BtaSummary>,
    /// Interner synchronized with `residual`.
    pub interner: &'a Interner,
}

/// Settled compile-time view returned by [`query_callable_residual`] for `f::residual`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallableResidualView {
    /// Residual function handle in [`ResidualZir::residual_module`].
    pub func_id: FuncId,
    /// Validated body region returned by [`read_callable_residual`].
    pub body: RegionId,
    /// Stage classification (always [`IntrospectStage::CompileTimeOnly`]).
    pub stage: IntrospectStage,
    /// Resolved canonical specialization handle, when present in [`SpecDedupTable`].
    pub canonical_spec: Option<CanonicalSpecId>,
    /// Level-2 post-fold [`CanonicalSpecHash`], when present in [`SpecDedupTable`].
    pub canonical_hash: Option<CanonicalSpecHash>,
    /// Upstream `PreSpecZir` content digest (`ResidualZir::pre_spec_hash`).
    pub pre_spec_hash: Digest,
    /// Canonical α-invariant BLAKE3 digest of `residual_module`.
    pub residual_digest: Digest,
    /// Count of `StageTag::FoldedConst` nodes reachable inside `body`.
    pub folded_nodes: usize,
    /// Count of `StageTag::Residual` nodes reachable inside `body`.
    pub residual_nodes: usize,
    /// Count of `StageTag::Pruned` nodes reachable inside `body`.
    pub pruned_nodes: usize,
    /// `true` iff `mix_cache` held a matching L1 or L2 entry for this callable.
    pub cache_hit: bool,
}

/// Evaluates `f::residual` against [`ResidualZir`], [`SpecDedupTable`], and
/// [`MixResidualCache`], delegating declaration & `#hint`-ceiling validation to
/// [`zed_check::introspect::read_callable_residual`].
pub fn query_callable_residual(
    ctx: &ResidualQueryContext<'_>,
    operand: &CallableOperand,
    spec_key: Option<SpecKey>,
    l1_key: Option<&MixL1Key>,
    stage: EvalStage,
    span: Span,
) -> Result<CallableResidualView, ResidualQueryError> {
    let (mut body, introspect_stage) =
        read_callable_residual(operand, stage, span).map_err(ResidualQueryError::Introspect)?;

    let (mut func_id, mut canonical_spec, mut canonical_hash) =
        resolve_operand_func(ctx, operand, body)?;

    if let Some(sk) = spec_key {
        let entry = ctx
            .spec_dedup
            .and_then(|t| t.lookup_key(sk).and_then(|cid| t.entry(cid)))
            .ok_or(ResidualQueryError::UnknownSpecKey(sk))?;
        canonical_spec = Some(entry.id);
        canonical_hash = Some(entry.hash);
        if let Some(zfid) = entry.zir_func {
            func_id = zfid;
            if let Some(fdef) = ctx.residual.residual_module.funcs.get(zfid) {
                body = fdef.body;
            }
        }
    }

    if ctx.residual.residual_module.regions.get(body).is_none() {
        return Err(ResidualQueryError::MissingResidualRegion { region: body });
    }
    if let Some(bta) = ctx.bta {
        check_bta_hint_ceiling(ctx.residual, func_id, body, bta, span)?;
    }
    let cache_hit = check_mix_cache_hit(ctx.mix_cache, l1_key, canonical_hash);
    let (folded_nodes, residual_nodes, pruned_nodes) = count_region_stage_tags(ctx.residual, body);
    let residual_digest =
        alpha_hash_module(&ctx.residual.residual_module, ctx.interner).unwrap_or(Digest::ZERO);
    Ok(CallableResidualView {
        func_id,
        body,
        stage: introspect_stage,
        canonical_spec,
        canonical_hash,
        pre_spec_hash: ctx.residual.pre_spec_hash,
        residual_digest,
        folded_nodes,
        residual_nodes,
        pruned_nodes,
        cache_hit,
    })
}

/// Convenience entry point resolving `f::residual` directly against a compiled
/// [`StagedUnit`], failing closed with [`ResidualQueryError::MissingResidualModule`]
/// when the unit has no elaborated [`ResidualZir`].
pub fn query_staged_callable_residual(
    staged: &StagedUnit,
    operand: &CallableOperand,
    spec_key: Option<SpecKey>,
    stage: EvalStage,
    span: Span,
    mix_cache: Option<&MixResidualCache>,
    interner: &Interner,
) -> Result<CallableResidualView, ResidualQueryError> {
    let residual = staged
        .residual
        .as_ref()
        .ok_or(ResidualQueryError::MissingResidualModule)?;
    let ctx = ResidualQueryContext {
        residual,
        spec_dedup: Some(&staged.spec_dedup.table),
        mix_cache,
        bta: None,
        interner,
    };
    query_callable_residual(&ctx, operand, spec_key, None, stage, span)
}

fn collect_reachable_regions(module: &zed_zir::ZirModule, root: RegionId) -> Vec<&zed_zir::Region> {
    let mut stack = vec![root];
    let mut seen = FastHashSet::default();
    let mut out = Vec::new();
    while let Some(rid) = stack.pop() {
        if !seen.insert(rid) {
            continue;
        }
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        out.push(reg);
        for &nid in &reg.nodes {
            if let Some(node) = module.nodes.get(nid) {
                push_child_regions(module, node.kind, &mut stack);
            }
        }
    }
    out
}

fn check_bta_hint_ceiling(
    residual: &ResidualZir,
    func_id: FuncId,
    root: RegionId,
    bta: &BtaSummary,
    span: Span,
) -> Result<(), ResidualQueryError> {
    let module = &residual.residual_module;
    if bta.values.len() != module.values.len() {
        return Err(ResidualQueryError::BtaModuleMismatch {
            bta_values: bta.values.len(),
            module_values: module.values.len(),
        });
    }
    let mut escapes = Vec::new();
    let mut check_val = |vid: zed_zir::ValueId, node: Option<zed_zir::NodeId>| {
        let vb = bta.values[vid.index()];
        if vb.is_hint && matches!(vb.bt, BindingTime::Dynamic) {
            escapes.push(HintEscape {
                func: func_id,
                value: Some(vid),
                node,
                kind: HintEscapeKind::DynamicFlow,
                span,
            });
        }
    };
    for reg in collect_reachable_regions(module, root) {
        for &vid in &reg.params {
            check_val(vid, None);
        }
        for &nid in &reg.nodes {
            for &vid in module.node_outputs(nid).unwrap_or(&[]) {
                check_val(vid, Some(nid));
            }
        }
    }
    if escapes.is_empty() {
        Ok(())
    } else {
        Err(ResidualQueryError::HintCeilingEscape { escapes })
    }
}

/// Builds a hash-consed [`ZirView`] over [`ResidualZir::residual_module`] for
/// compile-time `f::residual` structural queries (`design/04-06 §8.2`).
#[must_use]
pub fn build_residual_zir_view<'a>(
    residual: &'a ResidualZir,
    interner: &Interner,
    unit_name: &str,
) -> ZirView<'a> {
    let mut decls = Vec::with_capacity(residual.residual_module.funcs.len());
    for (idx, (fid, fdef)) in residual.residual_module.funcs.iter_enumerated().enumerate() {
        let decl_name = interner.resolve(fdef.name).unwrap_or("_").to_owned();
        decls.push(DeclRefMeta {
            func_id: fid,
            unit_name: unit_name.to_owned(),
            decl_name,
            written_pos: u32::try_from(idx).unwrap_or(u32::MAX),
            shape_ty: TypeId::from_u32(0),
            is_foreign_local: false,
            is_bodyless_foreign: false,
        });
    }
    ZirView::build(&residual.residual_module, interner, decls)
}

/// Audits every surface `f::residual` read inside `staged` against `residual`,
/// `spec_dedup`, `mix_cache`, and `bta`.
pub fn inspect_unit_residual_reads(
    staged: &StagedUnit,
    residual: &ResidualZir,
    mix_cache: Option<&MixResidualCache>,
    bta: Option<&BtaSummary>,
    compile_time_defs: &FastHashSet<DefId>,
    interner: &Interner,
) -> (Vec<CallableResidualView>, Vec<DiagDoc>) {
    let ctx = ResidualQueryContext {
        residual,
        spec_dedup: Some(&staged.spec_dedup.table),
        mix_cache,
        bta,
        interner,
    };
    inspect_ast_residual_reads(&staged.parsed, &staged.resolved, &ctx, compile_time_defs)
}

/// Audits every surface `f::residual` read in `(parsed, resolved)` against
/// `ctx`:
/// - `DefKind::Param` / `DefKind::Local` receivers fail with `E_INTROSPECT_DECL_REQUIRED`.
/// - Reads inside dynamic runtime definitions (not in `compile_time_defs`)
///   fail with `E_INTROSPECT_STAGE_VIOLATION` (`#hint` ceiling §3.7).
/// - Valid compile-time reads return settled [`CallableResidualView`]s sorted
///   deterministically by `(func_id, body)`.
pub fn inspect_ast_residual_reads(
    parsed: &ParseOutput,
    resolved: &ResolvedUnit,
    ctx: &ResidualQueryContext<'_>,
    compile_time_defs: &FastHashSet<DefId>,
) -> (Vec<CallableResidualView>, Vec<DiagDoc>) {
    let triggers = scan_shape_triggers(&parsed.arena, &parsed.top_decls, resolved, ctx.interner);
    let mut views = Vec::new();
    let mut diags = Vec::new();
    for hr in &triggers.hint_reads {
        if hr.kind != HintFacetKind::Residual {
            continue;
        }
        let stage = if compile_time_defs.contains(&hr.func_def) {
            EvalStage::CompileTime
        } else {
            EvalStage::Runtime
        };
        let operand =
            match build_ast_residual_operand(parsed, resolved, ctx, hr.expr_id, stage, hr.span) {
                Ok(op) => op,
                Err(diag) => {
                    diags.push(*diag);
                    continue;
                }
            };
        match query_callable_residual(ctx, &operand, None, None, stage, hr.span) {
            Ok(view) => views.push(view),
            Err(ResidualQueryError::Introspect(diag)) => diags.push(*diag),
            Err(err) => diags.push(*stage_diag(hr.span, err.to_string())),
        }
    }
    views.sort_unstable_by_key(|v| (v.func_id.0, v.body.0));
    diags.sort_unstable();
    (views, diags)
}

fn stage_diag(span: Span, msg: impl Into<String>) -> Box<DiagDoc> {
    Box::new(DiagDoc::error(E_INTROSPECT_STAGE_VIOLATION, span, msg))
}

fn build_ast_residual_operand(
    parsed: &ParseOutput,
    resolved: &ResolvedUnit,
    ctx: &ResidualQueryContext<'_>,
    expr_id: zed_syntax::ast::ExprId,
    stage: EvalStage,
    span: Span,
) -> Result<CallableOperand, Box<DiagDoc>> {
    let Some(Expr::ReadFacet { receiver, .. }) = parsed.arena.expr(expr_id) else {
        return Ok(CallableOperand::LocalFnValue {
            var_name: "<expr>".to_owned(),
        });
    };
    let recv_expr = parsed.arena.expr(*receiver);
    if matches!(recv_expr, Some(Expr::Lambda { .. })) {
        let msg = if stage == EvalStage::Runtime {
            "`::residual` on a lambda literal is restricted to compile-time stage (`#hint` ceiling)"
        } else {
            "inline lambda `::residual` is unavailable in ResidualZir"
        };
        return Err(stage_diag(span, msg));
    }
    let is_decl_ref = match recv_expr {
        Some(Expr::Name(_)) => true,
        Some(Expr::Field { receiver: base, .. }) => {
            matches!(
                resolved.expr_resolution(*base),
                Some(Resolution::UnitQual(_))
            )
        }
        _ => false,
    };
    let Some((def_id, info)) = is_decl_ref
        .then(|| resolved.expr_resolution(*receiver))
        .flatten()
        .and_then(|r| match r {
            Resolution::Single(did) => resolved.defs.get(*did).map(|i| (*did, i)),
            _ => None,
        })
    else {
        return Ok(CallableOperand::LocalFnValue {
            var_name: "<expr>".to_owned(),
        });
    };
    let name = ctx.interner.resolve(info.name).unwrap_or("_").to_owned();
    if matches!(info.kind, DefKind::Param | DefKind::Local) {
        return Ok(CallableOperand::LocalFnValue { var_name: name });
    }
    let funcs = &ctx.residual.residual_module.funcs;
    let fid = ctx
        .spec_dedup
        .and_then(|t| {
            t.entry(CanonicalSpecId::Base(def_id))
                .and_then(|e| e.zir_func)
        })
        .or_else(|| {
            funcs.iter_enumerated().find_map(|(f, fd)| {
                (ctx.interner.resolve(fd.name) == Some(name.as_str())).then_some(f)
            })
        });
    let Some((func_id, fdef)) = fid.and_then(|f| funcs.get(f).map(|d| (f, d))) else {
        let msg = if stage == EvalStage::Runtime {
            format!("`{name}::residual` is restricted to compile-time stage (`#hint` ceiling)")
        } else {
            format!("declared callable `{name}` is unavailable in ResidualZir")
        };
        return Err(stage_diag(span, msg));
    };
    Ok(CallableOperand::DeclaredFn {
        func_id,
        body: fdef.body,
        name,
    })
}

fn resolve_operand_func(
    ctx: &ResidualQueryContext<'_>,
    operand: &CallableOperand,
    body: RegionId,
) -> Result<(FuncId, Option<CanonicalSpecId>, Option<CanonicalSpecHash>), ResidualQueryError> {
    let module = &ctx.residual.residual_module;
    let fid = match operand {
        CallableOperand::DeclaredFn { func_id, .. } | CallableOperand::ZirRef { func_id, .. } => {
            if module.funcs.get(*func_id).is_none() {
                return Err(ResidualQueryError::MissingResidualFunc { func_id: *func_id });
            }
            *func_id
        }
        CallableOperand::LiteralLambda { .. } | CallableOperand::LocalFnValue { .. } => module
            .funcs
            .iter_enumerated()
            .find_map(|(f, fd)| (fd.body == body).then_some(f))
            .unwrap_or(FuncId(0)),
    };
    let (canon_id, canon_hash) = ctx
        .spec_dedup
        .and_then(|t| {
            t.shared_entries()
                .iter()
                .chain(t.base_entries.values())
                .find(|e| e.zir_func == Some(fid))
        })
        .map_or((None, None), |e| (Some(e.id), Some(e.hash)));
    Ok((fid, canon_id, canon_hash))
}

fn check_mix_cache_hit(
    mix_cache: Option<&MixResidualCache>,
    l1_key: Option<&MixL1Key>,
    canonical_hash: Option<CanonicalSpecHash>,
) -> bool {
    let Some(cache) = mix_cache else {
        return false;
    };
    if let Some(k) = l1_key
        && cache.peek_l1(k).is_some()
    {
        return true;
    }
    canonical_hash.is_some_and(|h| cache.lookup_l2(h).is_some())
}

fn count_region_stage_tags(residual: &ResidualZir, root: RegionId) -> (usize, usize, usize) {
    let module = &residual.residual_module;
    let (mut folded, mut res, mut pruned) = (0usize, 0usize, 0usize);
    for reg in collect_reachable_regions(module, root) {
        for &nid in &reg.nodes {
            for &vid in module.node_outputs(nid).unwrap_or(&[]) {
                match residual.side_table.get(vid) {
                    Some(StageTag::StaticConst(_)) => folded = folded.saturating_add(1),
                    Some(StageTag::Dynamic) => res = res.saturating_add(1),
                    Some(StageTag::Pruned) => pruned = pruned.saturating_add(1),
                    None => {}
                }
            }
        }
    }
    (folded, res, pruned)
}
