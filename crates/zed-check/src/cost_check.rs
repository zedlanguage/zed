//! On-demand symbolic cost, critical-path depth, memory-contract, and `@equivalent`
//! checker (`R6-03/cost-plan`, `design/04-06 §6`, `design/04-02 §5.3`, `design/05-05 §3.5`).
//!
//! Runs purely on-demand when any function carries `@cost(...)` / `with cost(...)` /
//! `@noalloc` / `@preallocated` / `@fused` / `@stack` / `@equivalent`, or when the
//! unit carries `@cost(#required);` — ZERO overhead on unannotated units.

#![forbid(unsafe_code)]

mod annot;
mod annot_expr;
mod derive;
mod derive_call;
mod derive_coll;
mod derive_finish;
mod derive_loop;
mod derive_rec;
mod derive_size;
pub mod diag;
mod equiv;
pub mod expr;
pub mod expr_dom;
pub mod expr_ops;
mod scc;
mod units;

use zed_hash::{Digest, FastHashMap};
use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, Decl, DeclId, ExprId, Param, Type};
use zed_zir::CostHint;

use annot::{ParsedFnCostClaims, SizeScope, parse_fn_cost_claims, parse_unit_cost_required};
use derive::{CalleeSummary, derive_fn_cost};
use equiv::{EquivFnInfo, check_unit_equivalents, unit_has_equiv_annot};
use scc::{collect_callee_indices, fn_subject_digest, tarjan_sccs};

pub use diag::{
    CostRefusal, E_COST_BARE_EXPR, E_COST_CLAIM_EXCEEDED, E_COST_INVALID_ANNOT, E_COST_LOWER_BOUND,
    E_COST_MEMORY_CONTRACT, E_COST_REASON_REQUIRED, E_COST_REQUIRED_MISSING, E_COST_TIME_UNIT,
    E_COST_UNBOUNDED_CLAIM, E_EQUIV_INVALID, W_EQUIV_MISSING_INPUTS,
};
pub use expr::{
    CostExpr, CostMonomial, CostTerm, ExpFactor, MAX_COST_TERMS, MAX_EXP_BASE_BITS, MAX_EXP_POWER,
    MAX_LOG_EXP, MAX_MONO_FACTORS, MAX_POLY_EXP, SizeVar,
};
pub use expr_dom::{
    at_most_dominates, big_o_dominates, little_o_dominates, monomial_big_o_dominates,
    monomial_little_o_dominates,
};
pub use expr_ops::to_zir_cost_hint;

/// Configuration for [`check_unit_cost_plan`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CostCheckConfig {
    /// Enforce `--strict` requirements (e.g. `@equivalent` must supply `inputs:`).
    pub strict_mode: bool,
}

/// Relation kind in a `@cost(...)` claim (`design/04-06 §6.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CostClaimKind {
    /// Asymptotic upper bound `O(g)`.
    BigO,
    /// Strict asymptotic upper bound `o(g)`.
    LittleO,
    /// Exact constant-factor upper bound `atMost(g)`.
    AtMost,
}

/// Declared work or depth bound claim.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CostClaim {
    /// Relation kind (`O`, `o`, or `atMost`).
    pub kind: CostClaimKind,
    /// Canonical symbolic bound expression.
    pub bound: CostExpr,
}

/// Declared memory and pipeline-fusion contract on one function.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct MemoryContract {
    /// `@noalloc`: zero heap allocation (`alloc_bytes_ub == 0`).
    pub noalloc: bool,
    /// `@preallocated` or `@preallocated(bytes: N)`: bounded preallocated buffer.
    pub preallocated_bytes: Option<u64>,
    /// `@fused`: zero materialized intermediate collections across pipelines.
    pub fused: bool,
    /// `@stack(bytes: N)`: exact bounded stack frame budget.
    pub stack_bytes_limit: Option<u64>,
}

/// Derived cost/depth/memory facet summary exposed via `f::cost`, `f::depth`,
/// `f::costWithMultipliers`, `f::depthWithMultipliers`, and `EdgeFact.cost`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CostFacetSummary {
    /// Asymptotic work normal form (`f::cost`).
    pub cost: CostExpr,
    /// Asymptotic critical-path depth normal form (`f::depth`).
    pub depth: CostExpr,
    /// Exact work upper bound with constant multipliers (`f::costWithMultipliers`).
    pub cost_with_multipliers: CostExpr,
    /// Exact critical-path depth upper bound with multipliers (`f::depthWithMultipliers`).
    pub depth_with_multipliers: CostExpr,
    /// Proved work lower bound (`W_lb`).
    pub work_lb: CostExpr,
    /// Proved heap allocation upper bound in bytes.
    pub alloc_bytes_ub: CostExpr,
    /// Proved stack frame upper bound in bytes (`u64::MAX` if unbounded).
    pub stack_bytes_ub: u64,
    /// `true` iff no intermediate collection is materialized across pipeline stages.
    pub fused: bool,
    /// Static preallocated buffer size if declared.
    pub preallocated_bytes: Option<u64>,
}

impl CostFacetSummary {
    /// Projects this summary to ZIR [`CostHint::WorkSpan`] for `EdgeFact.cost` publication.
    #[must_use]
    pub fn zir_cost_hint(&self) -> CostHint {
        to_zir_cost_hint(
            &self.work_lb,
            &self.cost_with_multipliers,
            &self.depth_with_multipliers,
            &self.alloc_bytes_ub,
        )
    }
}

/// Per-function checked cost plan result (ready for `CostCert` emission & ZIR publication).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedCostFn {
    /// Resolved definition identifier (`None` if unresolved).
    pub def_id: Option<DefId>,
    /// Source function name.
    pub name: String,
    /// Declaration span.
    pub span: Span,
    /// Canonical `Domain::Cert` BLAKE3 digest of this function's signature + body.
    pub subject_digest: Digest,
    /// Parsed `@cost` work claim, if declared.
    pub work_claim: Option<CostClaim>,
    /// Parsed `@cost(depth: ...)` claim, if declared.
    pub depth_claim: Option<CostClaim>,
    /// Optional `reason: "..."` for super-linearithmic cost.
    pub super_linearithmic_reason: Option<String>,
    /// Declared memory/fusion contract.
    pub memory_contract: MemoryContract,
    /// Derived facet summary (`f::cost`, `f::depth`, multipliers, `EdgeFact.cost`).
    pub facets: CostFacetSummary,
    /// ZIR `EdgeFact.cost` publication (`CostHint::WorkSpan`).
    pub edge_cost_hint: CostHint,
}

/// Verified `@equivalent` threshold dispatch record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedEquivalentSwitch {
    /// Annotation span.
    pub span: Span,
    /// Small-size branch callee name.
    pub then_fn: String,
    /// Large-size branch callee name.
    pub else_fn: String,
    /// Compile-time threshold constant `t >= 1`.
    pub threshold: u64,
    /// Whether `inputs:` generator was provided.
    pub has_inputs: bool,
    /// Number of explicit `cases: [...]` rows.
    pub explicit_cases: usize,
    /// Derived switch work upper bound `max_join(f::cost, g::cost)`.
    pub derived_work_ub: CostExpr,
}

/// Complete report emitted by [`check_unit_cost_plan`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CostCheckReport {
    /// `true` when unit-level `@cost(#required);` is active.
    pub unit_cost_required: bool,
    /// `true` when cost analysis ran (at least one cost/memory/equiv annotation or `@cost(#required);`).
    pub ran_analysis: bool,
    /// Checked function cost plans in source order.
    pub functions: Vec<CheckedCostFn>,
    /// Verified `@equivalent` dispatch switches.
    pub equivalents: Vec<CheckedEquivalentSwitch>,
    /// All diagnostics (errors + warnings).
    pub refusals: Vec<CostRefusal>,
}

impl CostCheckReport {
    /// Returns `true` iff zero error-level refusals occurred (warnings allowed).
    #[must_use]
    pub fn is_ok(&self) -> bool {
        self.refusals.iter().all(CostRefusal::is_warning)
    }

    /// Looks up a checked function record by name.
    #[must_use]
    pub fn get_fn(&self, name: &str) -> Option<&CheckedCostFn> {
        self.functions.iter().find(|f| f.name == name)
    }
}

struct FnDeclItem<'a> {
    def_id: Option<DefId>,
    name: String,
    span: Span,
    params: &'a [Param],
    body: ExprId,
    claims: ParsedFnCostClaims,
    scope: SizeScope,
}

/// Runs on-demand symbolic cost, depth, memory-contract, and `@equivalent` checking
/// over a parsed & resolved compilation unit (`O(V + E)` iterative SCC bottom-up).
#[must_use]
pub fn check_unit_cost_plan(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
    config: CostCheckConfig,
) -> CostCheckReport {
    let mut report = CostCheckReport::default();
    report.unit_cost_required =
        parse_unit_cost_required(ast, top_decls, interner, &mut report.refusals);
    let mut fns = collect_unit_fns(ast, top_decls, resolved, interner, &mut report.refusals);
    let triggered = report.unit_cost_required
        || !report.refusals.is_empty()
        || fns.iter().any(fn_has_cost_trigger)
        || unit_has_equiv_annot(ast, top_decls, interner);
    if !triggered {
        return report;
    }
    report.ran_analysis = true;
    report.functions = analyze_fn_sccs(
        ast,
        resolved,
        interner,
        &mut fns,
        report.unit_cost_required,
        &mut report.refusals,
    );
    let mut equiv_map: FastHashMap<DefId, EquivFnInfo> = FastHashMap::default();
    for cf in &report.functions {
        if let Some(d) = cf.def_id {
            equiv_map.insert(
                d,
                EquivFnInfo {
                    name: cf.name.clone(),
                    has_cost_annot: cf.work_claim.is_some(),
                    work_ub: cf.facets.cost_with_multipliers.clone(),
                },
            );
        }
    }
    check_unit_equivalents(
        ast,
        top_decls,
        resolved,
        interner,
        &equiv_map,
        config.strict_mode || report.unit_cost_required,
        &mut report.equivalents,
        &mut report.refusals,
    );
    report
}

fn analyze_fn_sccs(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    fns: &mut [FnDeclItem<'_>],
    unit_cost_required: bool,
    refusals: &mut Vec<CostRefusal>,
) -> Vec<CheckedCostFn> {
    let mut def_to_idx: FastHashMap<DefId, usize> = FastHashMap::default();
    for (idx, f) in fns.iter().enumerate() {
        if let Some(d) = f.def_id {
            def_to_idx.insert(d, idx);
        }
    }
    let adj: Vec<Vec<usize>> = fns
        .iter()
        .map(|f| collect_callee_indices(ast, resolved, f.body, &def_to_idx))
        .collect();
    let mut summaries: FastHashMap<DefId, CalleeSummary> = FastHashMap::default();
    let mut out: Vec<Option<CheckedCostFn>> = vec![None; fns.len()];
    for comp in tarjan_sccs(&adj) {
        let in_mutual = comp.len() > 1;
        for idx in comp {
            out[idx] = Some(analyze_one_fn(
                ast,
                resolved,
                interner,
                &mut fns[idx],
                in_mutual,
                unit_cost_required,
                &mut summaries,
                refusals,
            ));
        }
    }
    out.into_iter().flatten().collect()
}

#[expect(
    clippy::too_many_arguments,
    reason = "derives, validates, and records one SCC function summary"
)]
fn analyze_one_fn(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    f: &mut FnDeclItem<'_>,
    in_mutual: bool,
    unit_cost_required: bool,
    summaries: &mut FastHashMap<DefId, CalleeSummary>,
    refusals: &mut Vec<CostRefusal>,
) -> CheckedCostFn {
    let dc = derive_fn_cost(
        ast,
        interner,
        resolved,
        f.def_id,
        in_mutual,
        f.body,
        &mut f.scope,
        summaries,
    );
    let facets = CostFacetSummary {
        cost: dc.work_ub.asymptotic_normal_form(),
        depth: dc.depth_ub.asymptotic_normal_form(),
        cost_with_multipliers: dc.work_ub.clone(),
        depth_with_multipliers: dc.depth_ub.clone(),
        work_lb: dc.work_lb.clone(),
        alloc_bytes_ub: dc.alloc_bytes_ub.clone(),
        stack_bytes_ub: dc.stack_bytes_ub,
        fused: dc.fused,
        preallocated_bytes: f.claims.memory_contract.preallocated_bytes,
    };
    diag::validate_fn_contracts(
        &f.name,
        f.span,
        &f.claims,
        &facets,
        unit_cost_required,
        refusals,
    );
    if let Some(d) = f.def_id {
        summaries.insert(
            d,
            CalleeSummary {
                param_names: f.scope.param_names.clone(),
                work_lb: dc.work_lb,
                work_ub: dc.work_ub,
                depth_ub: dc.depth_ub,
                alloc_bytes_ub: dc.alloc_bytes_ub,
                stack_bytes_ub: dc.stack_bytes_ub,
                fused: dc.fused,
            },
        );
    }
    let edge_cost_hint = facets.zir_cost_hint();
    CheckedCostFn {
        def_id: f.def_id,
        name: f.name.clone(),
        span: f.span,
        subject_digest: fn_subject_digest(&f.name, f.params, f.body, ast, interner),
        work_claim: f.claims.work_claim.clone(),
        depth_claim: f.claims.depth_claim.clone(),
        super_linearithmic_reason: f.claims.super_linearithmic_reason.clone(),
        memory_contract: f.claims.memory_contract,
        facets,
        edge_cost_hint,
    }
}

fn collect_unit_fns<'a>(
    ast: &'a AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
    refusals: &mut Vec<CostRefusal>,
) -> Vec<FnDeclItem<'a>> {
    let mut out = Vec::new();
    for &did in top_decls {
        let mut annots: Vec<&Annot> = Vec::new();
        let mut cur = did;
        while let Some(Decl::Annotated { annots: a, decl }) = ast.decl(cur) {
            annots.extend(a.iter());
            cur = *decl;
        }
        let span = ast.decl_span(cur).unwrap_or_else(Span::synthetic);
        let Some(
            Decl::Function {
                name, params, body, ..
            }
            | Decl::Method {
                name, params, body, ..
            },
        ) = ast.decl(cur)
        else {
            continue;
        };
        let mut scope = SizeScope::default();
        for (i, p) in params.iter().enumerate() {
            let idx = u16::try_from(i).unwrap_or(u16::MAX);
            scope.param_names.push(p.name);
            scope.param_idx.insert(p.name, idx);
            let is_coll =
                p.ty.is_some_and(|t| is_collection_type_syntax(ast, interner, t));
            scope.param_is_coll.insert(idx, is_coll);
        }
        let claims = parse_fn_cost_claims(ast, interner, &annots, *body, &mut scope, refusals);
        let def_id = resolved.decl_def(cur);
        out.push(FnDeclItem {
            def_id,
            name: interner.resolve(*name).unwrap_or("_").to_owned(),
            span,
            params: params.as_slice(),
            body: *body,
            claims,
            scope,
        });
    }
    out
}

fn is_collection_type_syntax(
    ast: &AstArena,
    interner: &Interner,
    tid: zed_syntax::ast::TypeId,
) -> bool {
    match ast.ty(tid) {
        Some(Type::Array(_)) => true,
        Some(Type::Name(path) | Type::Apply { path, .. }) => path
            .last()
            .and_then(|s| interner.resolve(*s))
            .is_some_and(|n| {
                matches!(
                    n,
                    "Array" | "Seq" | "Map" | "Set" | "Vec" | "Bytes" | "String" | "str"
                )
            }),
        _ => false,
    }
}

fn fn_has_cost_trigger(f: &FnDeclItem<'_>) -> bool {
    f.claims.cost_span.is_some()
        || f.claims.work_claim.is_some()
        || f.claims.depth_claim.is_some()
        || f.claims.memory_contract != MemoryContract::default()
}
