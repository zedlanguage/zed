//! Closed 6-entry termination catalog, polynomial BKN07 size-change
//! lexicographic ranking inference, and per-definition termination/resource
//! verdicts (`design/05-02 §4.1–§4.4`, `design/03-04 §4.6`, `R4-02a/descent-table`).
//!
//! All traversals are strictly iterative (`O(V + E)` Tarjan SCC, polynomial
//! BKN07 rank synthesis, `zed-domains` UTVPI refutation proving — zero native
//! AST recursion, zero exponential closure, `#![forbid(unsafe_code)]`).

pub(crate) mod annots;
mod bkn07;
mod catalog;
pub(crate) mod facts;
mod facts_call;
mod facts_expr;
mod facts_pat;
pub(crate) mod loops;
mod numeric;
pub(crate) mod numeric_expr;
mod numeric_measure;
mod scopes;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{Decl, DeclId, ExprId};

use crate::call_bound::{CallBound, MemoryVerdict};
use crate::descent::annots::{collect_unit_term_flags, extract_decl_annots};
use crate::descent::catalog::{SccMemberData, classify_scc};
use crate::descent::facts::{FnWalkSpec, analyze_fn_body};
use crate::descent::numeric_expr::extract_affine_expr;
use crate::env::{TypeEnv, TypedUnit};
use crate::infer::CheckInputs;
use crate::infer_decl::order::order_top_decls_sccs;
use crate::rec::NonTotalCallSite;

/// Stable diagnostic code: `@total` function could not be proved terminating.
pub const E_TOTAL_UNPROVED_TERMINATION: &str = "E_TOTAL_UNPROVED_TERMINATION";
/// Stable diagnostic code: invalid `@fuel(n)` bound (non-constant or `<= 0`).
pub const E_INVALID_FUEL: &str = "E_INVALID_FUEL";
/// Stable diagnostic code: mutually recursive SCC has partial or conflicting `@fuel(n)` annotations.
pub const E_FUEL_SCC_MISMATCH: &str = "E_FUEL_SCC_MISMATCH";
/// Stable diagnostic code: explicit `@measure(e)` / `@decreases(e)` invalid or unproved.
pub const E_INVALID_MEASURE: &str = "E_INVALID_MEASURE";
/// Stable diagnostic code: `@preallocated` function lacks a static constant memory verdict.
pub const E_PREALLOCATED_UNBOUNDED: &str = "E_PREALLOCATED_UNBOUNDED";

/// Parameter size relation recorded on a BKN07 size-change graph edge.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SizeRel {
    /// Strict decrease (`dst < src`).
    Strict,
    /// Non-increasing preservation (`dst <= src`).
    Weak,
}

/// Semantic origin proving a [`SizeChangeEdge`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DescentOrigin {
    /// Strictly proper subterm from `match` destructuring or field projection on non-negative `Mu`.
    StructuralSubterm,
    /// Linear difference/UTVPI numeric decrease (`x - c` or `y < x`).
    NumericDiff,
    /// Constant-factor integer division (`x div d`, `d >= 2`) on positive `x`.
    NumericDiv(i64),
    /// Explicitly declared and `zed-domains`-verified `@measure(e)` expression.
    ExplicitMeasure,
}

/// Single directed parameter relation `src_param -> dst_param` at a recursive call site.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SizeChangeEdge {
    /// Zero-based parameter index in the caller function.
    pub src_param: usize,
    /// Zero-based parameter index in the callee function.
    pub dst_param: usize,
    /// Strict (`<`) or weak (`<=`) decrease relation.
    pub rel: SizeRel,
    /// Evidence origin proving this edge.
    pub origin: DescentOrigin,
}

/// BKN07 size-change graph recorded for one intra-SCC recursive call site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SizeChangeGraph {
    /// Call expression handle (`Expr::Call` or `Expr::MethodCall`).
    pub call_expr: ExprId,
    /// Caller definition handle.
    pub caller: DefId,
    /// Callee definition handle.
    pub callee: DefId,
    /// Source span of the recursive call site.
    pub span: Span,
    /// Proved `(src_param -> dst_param)` size-change edges at this call site.
    pub edges: Vec<SizeChangeEdge>,
    /// True iff this recursive call occurs strictly in tail position.
    pub is_tail_call: bool,
}

/// One function's chosen parameter slot within a lexicographic ranking level.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LexRankSlot {
    /// Function definition handle.
    pub def_id: DefId,
    /// Zero-based formal parameter index.
    pub param_index: usize,
    /// Interned formal parameter name.
    pub param_name: SymId,
}

/// Single component level of a BKN07 lexicographic ranking tuple across an SCC.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LexRankLevel {
    /// Per-function parameter assignments sorted deterministically by `DefId`.
    pub def_params: Vec<LexRankSlot>,
}

/// Concrete reason why termination could not be established in the 6-entry catalog.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CycleWitnessReason {
    /// No polynomial BKN07 lexicographic tuple decreases around the recursive cycle.
    NoLexicographicRank,
    /// Body invokes a value carrying a negative recursive `Mu` type (`design/03-04 §4.6`).
    NegativeRecursiveCall {
        /// Offending call expression handle.
        call_expr: ExprId,
        /// Source span of the call site.
        span: Span,
    },
    /// Loop lacks a finite domain, decreasing numeric variant, or finite-height `fix` order.
    UnboundedLoop {
        /// Offending loop or `for` expression handle.
        loop_expr: ExprId,
        /// Source span of the loop.
        span: Span,
    },
    /// Explicit `@measure(e)` could not be proved non-negative and strictly decreasing.
    InvalidMeasure,
    /// Body invokes an external callee whose own termination is unproved.
    UnprovedCallee {
        /// Unproved callee definition handle.
        callee: DefId,
    },
    /// Collection combinator targets a non-finite collection/range.
    NonFiniteCombinator,
    /// Body performs an indirect call through an unproved function value or callback.
    IndirectCall {
        /// Offending call or callback expression handle.
        call_expr: ExprId,
        /// Source span of the indirect call site.
        span: Span,
    },
}

/// Deterministic failure witness attached to [`EndingVerdict::Unproved`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CycleWitness {
    /// Sorted `DefId`s participating in the unranked cycle or failure chain.
    pub cycle_defs: Vec<DefId>,
    /// Exact intra-SCC call-site [`SizeChangeGraph`]s remaining unranked.
    pub call_sites: Vec<SizeChangeGraph>,
    /// Structured refusal reason.
    pub reason: CycleWitnessReason,
}

/// Closed 6-entry termination proof kind (`design/05-02 §4.2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TerminationProofKind {
    /// Entry 1: non-recursive straight-line DAG.
    Acyclic,
    /// Entry 2: structural descent on a finite contractive non-negative `Mu`/compound type.
    StructuralDescent {
        /// Zero-based descending parameter index.
        param_index: usize,
        /// Interned parameter name.
        param_name: SymId,
    },
    /// Entry 3: `zed-domains`-verified lower-bounded numeric descent.
    NumericDescent {
        /// Zero-based descending parameter index.
        param_index: usize,
        /// Interned parameter name.
        param_name: SymId,
        /// Verified finite lower bound on entry to recursive calls.
        lower_bound: Int,
    },
    /// Entry 4: finite collection combinators (`.fold`, `.map`, `.filter`, `.scan`, `.join`).
    FiniteCombinator {
        /// Number of verified finite combinator sites in the body.
        combinator_count: usize,
    },
    /// Entry 5: bounded `for` / numeric-variant `loop` / finite-height `IterationOrder::Fix`.
    BoundedLoop {
        /// Total verified bounded loops in the body.
        loop_count: usize,
        /// Count of loops classified as finite-height `IterationOrder::Fix`.
        fix_count: usize,
    },
    /// Entry 6: polynomial BKN07 lexicographic size-change composition.
    Lexicographic {
        /// Synthesized lexicographic parameter tuple levels `[L_0, L_1, ...]`.
        levels: Vec<LexRankLevel>,
    },
    /// Explicit `@measure(e)` / `@decreases(e)` proved non-negative and strictly decreasing.
    ExplicitMeasure {
        /// Verified measure expression handle.
        measure_expr: ExprId,
    },
}

/// Top-level termination verdict per definition (`design/05-02 §4.4`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EndingVerdict {
    /// Stably proved terminating via the closed 6-entry catalog or `@measure`.
    AlwaysEnds(TerminationProofKind),
    /// Explicitly bounded by `@fuel(n)` (`n >= 1`), carrying `| #fuelExhausted` capability.
    FuelBounded {
        /// Compile-time positive fuel cap.
        fuel: u64,
        /// Interned `#fuelExhausted` failure atom symbol.
        exhaust_atom: SymId,
    },
    /// Could not be proved terminating within the polynomial catalog.
    Unproved(CycleWitness),
}

/// Complete termination, call-bound, and memory verdict for one callable definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DefTerminationVerdict {
    /// Definition handle of the callable.
    pub def_id: DefId,
    /// Interned callable name.
    pub name: SymId,
    /// Declaration source span.
    pub span: Span,
    /// True when `@total` applies to this definition.
    pub is_total_annotated: bool,
    /// True when `@preallocated` applies to this definition.
    pub is_preallocated: bool,
    /// Validated `@fuel(n)` bound when explicitly present.
    pub fuel_limit: Option<u64>,
    /// Interned `#fuelExhausted` atom capability when `fuel_limit.is_some()`.
    pub fuel_exhaust_atom: Option<SymId>,
    /// Termination proof, fuel bound, or cycle witness.
    pub ending: EndingVerdict,
    /// Closed-form call/step complexity bound.
    pub call_bound: CallBound,
    /// Static memory usage verdict.
    pub memory: MemoryVerdict,
    /// Intra-SCC recursive call-site size-change graphs extracted for this definition.
    pub size_change_graphs: Vec<SizeChangeGraph>,
}

/// Unit-level termination and resource verdict table stored on [`TypeEnv`] and
/// [`TypedUnit`] for downstream `zed-verify` (`term-verify`) and `zed-stage`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TerminationTable {
    /// Per-definition verdicts keyed by [`DefId`].
    pub verdicts: FastHashMap<DefId, DefTerminationVerdict>,
    /// Deterministic callee-first definition ordering.
    pub def_order: Vec<DefId>,
    /// Per-recursive-SCC extracted [`SizeChangeGraph`] sets.
    pub scc_graphs: Vec<Vec<SizeChangeGraph>>,
}

impl TerminationTable {
    /// Returns the termination & resource verdict for definition `def`, if any.
    #[must_use]
    pub fn get(&self, def: DefId) -> Option<&DefTerminationVerdict> {
        self.verdicts.get(&def)
    }

    /// Returns `true` iff `def` is statically proved terminating (`AlwaysEnds` or `FuelBounded`).
    #[must_use]
    pub fn is_proven_total(&self, def: DefId) -> bool {
        self.verdicts.get(&def).is_some_and(|v| {
            matches!(
                v.ending,
                EndingVerdict::AlwaysEnds(_) | EndingVerdict::FuelBounded { .. }
            )
        })
    }

    /// Returns the number of analyzed definitions in this table.
    #[must_use]
    pub fn len(&self) -> usize {
        self.verdicts.len()
    }

    /// Returns `true` when zero callable definitions were analyzed.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.verdicts.is_empty()
    }
}

impl TypedUnit {
    /// Returns the unit-level termination, BKN07 descent, and call/memory verdict table.
    #[must_use]
    pub const fn termination_table(&self) -> &TerminationTable {
        &self.termination
    }

    /// Returns the termination and resource verdict for definition `def`, if any.
    #[must_use]
    pub fn termination_verdict(&self, def: DefId) -> Option<&DefTerminationVerdict> {
        self.termination.get(def)
    }
}

/// Runs the closed 6-entry termination catalog, polynomial BKN07 size-change
/// inference, and call/memory bound synthesis across `top_decls` in callee-first
/// SCC order, storing results in `env.termination`.
pub(crate) fn analyze_unit_termination(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
    fuel_exhaust_sym: SymId,
) {
    let unit_flags = collect_unit_term_flags(inputs.ast, top_decls, inputs.interner);
    let mut non_total_by_def: FastHashMap<DefId, Vec<NonTotalCallSite>> = FastHashMap::default();
    for site in &env.rec.non_total_calls {
        if let Some(owner) = site.enclosing_def {
            non_total_by_def.entry(owner).or_default().push(*site);
        }
    }
    let all_callables = scopes::collect_all_callable_decls(inputs.ast, top_decls);
    let mut pending_locals: Vec<DeclId> = Vec::new();
    analyze_callable_sccs(
        env,
        inputs,
        &all_callables,
        unit_flags,
        fuel_exhaust_sym,
        &mut non_total_by_def,
        &mut pending_locals,
    );
    scopes::analyze_non_fn_top_decls(
        env,
        inputs,
        top_decls,
        unit_flags,
        fuel_exhaust_sym,
        &mut non_total_by_def,
        &mut pending_locals,
    );
    scopes::analyze_annotated_local_decls(
        env,
        inputs,
        pending_locals,
        unit_flags,
        fuel_exhaust_sym,
        &mut non_total_by_def,
    );
}

/// Decomposes `decls` into callee-first Tarjan SCCs and runs the closed 6-entry
/// termination catalog across every callable SCC (`top-level` and `block-local`).
pub(super) fn analyze_callable_sccs(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    decls: &[DeclId],
    unit_flags: annots::UnitTermFlags,
    fuel_exhaust_sym: SymId,
    non_total_by_def: &mut FastHashMap<DefId, Vec<NonTotalCallSite>>,
    pending_locals: &mut Vec<DeclId>,
) {
    let sccs = order_top_decls_sccs(inputs.ast, decls, inputs.resolved);
    for scc in &sccs {
        let (scc_set, extracted) = extract_scc_callables(
            env,
            inputs,
            decls,
            &scc.decl_indices,
            unit_flags,
            fuel_exhaust_sym,
        );
        if extracted.is_empty() {
            continue;
        }
        let sigs: Vec<crate::env::FnSig> = extracted
            .iter()
            .filter_map(|(d, _, _)| env.fn_sigs.get(d).cloned())
            .collect();
        let mut scc_measures: FastHashMap<DefId, crate::descent::numeric_expr::AffineExpr> =
            FastHashMap::default();
        for (def_id, _, annots) in &extracted {
            if let Some((eid, _)) = annots.measure
                && let Some(aff) = extract_affine_expr(inputs.ast, inputs.interner, eid)
            {
                scc_measures.insert(*def_id, aff);
            }
        }
        let mut members = Vec::with_capacity(extracted.len());
        for ((def_id, body, annots), sig) in extracted.into_iter().zip(sigs.iter()) {
            let spec = FnWalkSpec {
                def_id,
                sig,
                body,
                scc_members: &scc_set,
                explicit_measure: scc_measures.get(&def_id),
                scc_measures: &scc_measures,
            };
            let analysis = analyze_fn_body(env, inputs, &spec);
            pending_locals.extend(analysis.annotated_local_decls.iter().copied());
            let neg_rec_calls = non_total_by_def.remove(&def_id).unwrap_or_default();
            members.push(SccMemberData {
                def_id,
                sig,
                annots,
                analysis,
                neg_rec_calls,
            });
        }
        classify_scc(env, inputs, scc.is_recursive, members);
    }
}

fn extract_scc_callables(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    decls: &[DeclId],
    indices: &[usize],
    unit_flags: annots::UnitTermFlags,
    fuel_exhaust_sym: SymId,
) -> (
    FastHashSet<DefId>,
    Vec<(DefId, ExprId, annots::DeclTermAnnots)>,
) {
    let mut scc_set: FastHashSet<DefId> = FastHashSet::default();
    let mut extracted = Vec::new();
    for &decl_idx in indices {
        let raw_decl = decls[decl_idx];
        let (inner_decl, annots) = extract_decl_annots(
            env,
            inputs.ast,
            inputs.interner,
            raw_decl,
            unit_flags,
            fuel_exhaust_sym,
        );
        let Some(body) = callable_body(inputs.ast, inner_decl) else {
            continue;
        };
        let Some(def_id) = inputs.resolved.decl_def(inner_decl) else {
            continue;
        };
        if !env.fn_sigs.contains_key(&def_id) || env.termination.verdicts.contains_key(&def_id) {
            continue;
        }
        scc_set.insert(def_id);
        extracted.push((def_id, body, annots));
    }
    (scc_set, extracted)
}

fn callable_body(ast: &zed_syntax::ast::AstArena, decl_id: DeclId) -> Option<ExprId> {
    match ast.decl(decl_id) {
        Some(Decl::Function { body, .. } | Decl::Method { body, .. }) => Some(*body),
        _ => None,
    }
}
