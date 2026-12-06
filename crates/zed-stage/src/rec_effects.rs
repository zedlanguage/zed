//! Independent fail-closed verification and `CompileDag` `Effects(scc)`
//! publication of recursive termination certificates, `@preallocated` static
//! memory bounds, and Euler-tour `.fold`/`.map` plans (`design/05-02 §4.1–§4.5`,
//! `R4-02a/term-verify`).
//!
//! Never trusts `zed-check` termination or static-memory flags blindly: every
//! SCC's [`TerminationCert`] is canonical-encoded, decoded, and independently
//! replayed through [`zed_verify::verify_termination_cert`] before
//! [`PublishedEndingVerdict::AlwaysEnds`] or [`MemoryVerdict::StaticBytes`] may
//! be published onto [`CompileDag`].

#[path = "rec_effects_guards.rs"]
pub(crate) mod guards;

use zed_check::{
    CallBound, CycleWitnessReason, DefTerminationVerdict, E_PREALLOCATED_UNBOUNDED,
    E_TOTAL_UNPROVED_TERMINATION, EndingVerdict, MemoryVerdict, TerminationProofKind, TypedUnit,
    check_unit, standard_prelude_with_collections,
};
use zed_diag::DiagDoc;
use zed_ds::DenseMap;
use zed_hash::{Digest, FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena, DeclId, ExprId};
use zed_syntax::{ParseOutput, parse_module};
use zed_verify::{TerminationCert, TerminationVerifyError, VerifiedTerminationReport};
use zed_zir::{FuncId, ZirModule};

use crate::dag::{CompileDag, CompileNodeId};
use crate::dag_build::build_unit_compile_dag;
use crate::rec_effects_ast::scan_callable_decls;
use crate::rec_effects_cert::{CertBuildCtx, build_scc_termination_cert, group_verdicts_into_sccs};
use crate::rec_effects_pub::{
    PublishState, ensure_scc_effects_node, map_defs_to_existing_effects_nodes, publish_euler_ops,
    reverify_sccs_against_zir_module,
};

/// Fail-closed termination verdict published after independent `zed-verify` replay.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PublishedEndingVerdict {
    /// Independently verified terminating (`Grade::Proved`) backed by `cert_digest`.
    AlwaysEnds {
        /// Closed 6-entry catalog or `@measure` proof kind.
        proof_kind: TerminationProofKind,
        /// Verified canonical `Domain::Zir` digest of the SCC [`TerminationCert`].
        cert_digest: Digest,
    },
    /// Explicitly `@fuel(n)`-capped (`Grade::Checked`) backed by `cert_digest`.
    FuelBounded {
        /// Positive fuel limit.
        fuel: u64,
        /// Exhaustion atom symbol (`#fuelExhausted`).
        exhaust_atom: SymId,
        /// Verified canonical `Domain::Zir` digest of the SCC [`TerminationCert`].
        cert_digest: Digest,
    },
    /// Unproved by checker OR rejected fail-closed by `zed-verify`.
    Unproved {
        /// Checker refusal reason when `zed-check` refused termination.
        reason: Option<CycleWitnessReason>,
        /// Verifier rejection reason when `zed-verify` rejected a certificate.
        verify_error: Option<TerminationVerifyError>,
    },
}

/// Published verified recursion, termination, and static-memory effect for one callable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledRecEffect {
    /// Callable definition handle.
    pub def_id: DefId,
    /// Interned callable name.
    pub name: SymId,
    /// Deterministic SCC identifier matching `CompileNodeKind::Effects(scc_id)`.
    pub scc_id: u32,
    /// Published [`crate::CompileNodeKind::Effects`] vertex handle in [`CompileDag`].
    pub dag_effects_node: CompileNodeId,
    /// Fail-closed verified termination verdict.
    pub ending: PublishedEndingVerdict,
    /// Published call/step bound (`CallBound::Unbounded` on any verification failure).
    pub call_bound: CallBound,
    /// Published memory verdict (`MemoryVerdict::StaticBytes` ONLY after `zed-verify` confirmation).
    pub memory: MemoryVerdict,
    /// Canonical `Domain::Zir` certificate digest when verified.
    pub cert_digest: Option<Digest>,
    /// Independent verifier report when verified.
    pub verified_report: Option<VerifiedTerminationReport>,
}

/// Euler-tour structural traversal kind published from `R4-02a/fold-map-rec`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PublishedEulerKind {
    /// Structurally terminating recursive `.fold` over a value-position `Mu` SCC.
    RecFold {
        /// Target recursive declaration `DefId` when named.
        target_def: Option<DefId>,
        /// Number of mutually recursive members in the folded type SCC.
        scc_member_count: usize,
        /// True when independent recursive children may contract in parallel.
        parallel_independent_children: bool,
        /// Preceding `.map` expression handle when eligible for `.map.fold` deforestation fusion.
        fused_from_map: Option<ExprId>,
    },
    /// Structurally terminating regular parameterized `.map` over a `type`/`struct`.
    RecMap {
        /// Target declaration `DefId`.
        target_def: DefId,
        /// True when the mapped declaration belongs to a cyclic recursive type SCC.
        is_recursive: bool,
        /// True when all callbacks are identity with zero failure atoms.
        identity_preserving: bool,
        /// Preceding composable `.map` expression handle (`g . f`).
        composed_from_map: Option<ExprId>,
        /// True when eligible for direct `.map.fold` fusion.
        map_fold_fusion_ready: bool,
    },
}

/// Published Euler-tour `.fold`/`.map` traversal metadata linked to its enclosing SCC effect node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PublishedEulerOp {
    /// Expression handle of the `.fold` or `.map` call site.
    pub expr: ExprId,
    /// Enclosing callable SCC identifier, when inside a top-level callable.
    pub enclosing_scc: Option<u32>,
    /// Published [`crate::CompileNodeKind::Effects`] node of the enclosing SCC, when present.
    pub dag_effects_node: Option<CompileNodeId>,
    /// Traversal & fusion law metadata.
    pub kind: PublishedEulerKind,
    /// Source span of the call expression.
    pub span: Span,
}

/// Per-SCC certificate verification record stored in [`RecEffectsTable`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedSccEffects {
    /// Deterministic SCC identifier.
    pub scc_id: u32,
    /// Published [`crate::CompileNodeKind::Effects`] vertex handle in [`CompileDag`].
    pub dag_node: CompileNodeId,
    /// Member definition handles in deterministic order.
    pub members: Vec<DefId>,
    /// Synthesized or externally supplied [`TerminationCert`], if any.
    pub cert: Option<TerminationCert>,
    /// Canonical binary payload of `cert` when verified.
    pub encoded_cert: Option<Vec<u8>>,
    /// Independent verification report returned by `zed-verify`.
    pub report: Option<VerifiedTerminationReport>,
    /// Verifier rejection error when fail-closed rejection occurred.
    pub verify_error: Option<TerminationVerifyError>,
}

/// Unit-level published termination, `@preallocated`, and Euler-tour effects table.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RecEffectsTable {
    /// Per-SCC verified records in callee-first order.
    pub sccs: Vec<VerifiedSccEffects>,
    /// Per-definition published effects keyed by [`DefId`].
    pub defs: FastHashMap<DefId, CompiledRecEffect>,
    /// Deterministic callee-first definition ordering.
    pub def_order: Vec<DefId>,
    /// Published Euler-tour `.fold` / `.map` plans sorted deterministically by `ExprId`.
    pub euler_ops: Vec<PublishedEulerOp>,
    /// Maps each SCC identifier to its [`crate::CompileNodeKind::Effects`] node in [`CompileDag`].
    pub effects_nodes: FastHashMap<u32, CompileNodeId>,
}

impl RecEffectsTable {
    /// Returns the published effect record for callable `def`, if any.
    #[must_use]
    pub fn get(&self, def: DefId) -> Option<&CompiledRecEffect> {
        self.defs.get(&def)
    }

    /// Returns the SCC verification record for `scc_id`, if any.
    #[must_use]
    pub fn scc(&self, scc_id: u32) -> Option<&VerifiedSccEffects> {
        self.sccs.iter().find(|s| s.scc_id == scc_id)
    }

    /// Returns `true` iff `def` has an independently verified `AlwaysEnds` verdict.
    #[must_use]
    pub fn is_verified_always_ends(&self, def: DefId) -> bool {
        matches!(
            self.defs.get(&def).map(|e| &e.ending),
            Some(PublishedEndingVerdict::AlwaysEnds { .. })
        )
    }

    /// Returns the independently verified `StaticBytes(b)` bound for `def`, if any.
    #[must_use]
    pub fn verified_static_bytes(&self, def: DefId) -> Option<u64> {
        match self.defs.get(&def).map(|e| e.memory) {
            Some(MemoryVerdict::StaticBytes(b)) => Some(b),
            _ => None,
        }
    }

    /// Returns the published Euler-tour record for expression `expr`, if any.
    #[must_use]
    pub fn euler_op(&self, expr: ExprId) -> Option<&PublishedEulerOp> {
        self.euler_ops.iter().find(|op| op.expr == expr)
    }

    /// Number of published callable definitions.
    #[must_use]
    pub fn len(&self) -> usize {
        self.defs.len()
    }

    /// True when zero callable definitions were published.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.defs.is_empty()
    }
}

/// Complete single-pass output of [`compile_and_publish_rec_effects`].
#[derive(Debug)]
pub struct StagedRecEffects {
    /// Parsed AST output.
    pub parsed: ParseOutput,
    /// Name resolution output.
    pub resolved: ResolvedUnit,
    /// Checked unit produced in a single pass (`max_check_executions == 1`).
    pub typed: TypedUnit,
    /// Fact-level compilation DAG containing published `CompileNodeKind::Effects` nodes.
    pub dag: CompileDag,
    /// Independently verified termination, memory, and Euler-tour effects table.
    pub effects: RecEffectsTable,
    /// Number of checking executions performed per declaration (`<= 1`).
    pub max_check_executions: usize,
}

/// Single-pass end-to-end Zed source pipeline: parses, resolves, runs `zed-check`
/// ONCE (`max_check_executions == 1`), builds [`CompileDag`], synthesizes
/// [`TerminationCert`]s, independently verifies every SCC via `zed-verify`, and
/// publishes verified [`RecEffectsTable`] + `CompileNodeKind::Effects` handles.
#[must_use]
pub fn compile_and_publish_rec_effects(
    file: FileId,
    source: &str,
    interner: &mut Interner,
) -> StagedRecEffects {
    let parsed = parse_module(file, source, interner);
    let prelude = standard_prelude_with_collections(interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, interner, &prelude);
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        interner,
        Some(source),
    );
    let mut built = build_unit_compile_dag(&parsed.arena, &parsed.top_decls, &resolved, interner);
    let effects = publish_rec_effects_from_typed(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        interner,
        &mut built.dag,
    );
    StagedRecEffects {
        parsed,
        resolved,
        typed,
        dag: built.dag,
        effects,
        max_check_executions: 1,
    }
}

/// Translates `typed`'s termination verdicts and `.fold`/`.map` plans into
/// self-contained [`TerminationCert`]s, independently verifies every SCC through
/// `zed-verify` (strictly fail-closed), and publishes verified effects onto `dag`.
#[must_use]
pub fn publish_rec_effects_from_typed(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    dag: &mut CompileDag,
) -> RecEffectsTable {
    let decl_info = scan_callable_decls(ast, top_decls, resolved, typed, interner);
    let scc_groups = group_verdicts_into_sccs(typed.termination_table(), &decl_info);
    let existing = map_defs_to_existing_effects_nodes(dag);
    let neg_defs: FastHashSet<DefId> = typed
        .rec_summary()
        .non_total_calls
        .iter()
        .filter_map(|s| s.enclosing_def)
        .collect();

    let mut state = PublishState::new();
    for (raw_idx, members) in scc_groups.into_iter().enumerate() {
        let scc_id = raw_idx as u32;
        let span = members
            .first()
            .and_then(|d| typed.termination_verdict(*d))
            .map_or_else(Span::synthetic, |v| v.span);
        let dag_node = ensure_scc_effects_node(dag, scc_id, &members, &existing, span);
        let verdicts: Vec<&DefTerminationVerdict> = members
            .iter()
            .filter_map(|d| typed.termination_verdict(*d))
            .collect();
        let build_ctx = CertBuildCtx {
            ast,
            typed,
            decl_info: &decl_info,
            interner,
            verified_callees: &state.verified_callees,
            neg_defs: &neg_defs,
        };
        let cert = build_scc_termination_cert(&build_ctx, scc_id, &members);
        state.publish_scc(scc_id, dag_node, members, &verdicts, cert, Some(interner));
    }

    publish_euler_ops(typed, &decl_info, &state.def_to_scc, &mut state.table);
    state.table
}

/// Enforces fail-closed `zed-verify` termination and `@preallocated` results on
/// `typed.diags` for every annotated callable whose certificate was rejected or
/// downgraded during independent verification.
pub(crate) fn enforce_verified_rec_effects(
    typed: &mut TypedUnit,
    effects: &RecEffectsTable,
    interner: &Interner,
) {
    enforce_verified_rec_effects_for_defs(typed, effects, interner, &effects.def_order);
}

fn enforce_verified_rec_effects_for_defs(
    typed: &mut TypedUnit,
    effects: &RecEffectsTable,
    interner: &Interner,
    defs: &[DefId],
) {
    for &def_id in defs {
        if let (Some(eff), Some(verdict)) = (effects.get(def_id), typed.termination_verdict(def_id))
        {
            let (name, span, is_total, is_prealloc, checker_proved, had_static_mem) = (
                verdict.name,
                verdict.span,
                verdict.is_total_annotated,
                verdict.is_preallocated,
                !matches!(verdict.ending, EndingVerdict::Unproved(_)),
                matches!(verdict.memory, MemoryVerdict::StaticBytes(_)),
            );
            let fn_name = interner.resolve(name).unwrap_or("?");
            if is_total
                && checker_proved
                && let PublishedEndingVerdict::Unproved {
                    ref verify_error, ..
                } = eff.ending
            {
                let reason = match verify_error {
                    Some(err) => format!(": {err}"),
                    None => ": no verifiable termination certificate could be synthesized".into(),
                };
                typed.diags.push(
                    DiagDoc::error(
                        E_TOTAL_UNPROVED_TERMINATION,
                        span,
                        format!(
                            "`@total` function `{fn_name}` failed independent termination verification{reason}"
                        ),
                    )
                    .with_note(
                        "ensure every callee is proved `@total` (not merely `@fuel`-bounded) and avoid uninstrumented indirect/negative-recursive calls",
                    ),
                );
            }
            if is_prealloc && had_static_mem && effects.verified_static_bytes(def_id).is_none() {
                let reason = match &eff.ending {
                    PublishedEndingVerdict::Unproved {
                        verify_error: Some(err),
                        ..
                    } => format!(": {err}"),
                    _ => String::new(),
                };
                typed.diags.push(
                    DiagDoc::error(
                        E_PREALLOCATED_UNBOUNDED,
                        span,
                        format!(
                            "`@preallocated` function `{fn_name}` failed independent static-memory verification{reason}"
                        ),
                    )
                    .with_note(
                        "avoid heap allocations (tuples, closures, strings, ranges, collections) and non-tail recursion inside `@preallocated` functions",
                    ),
                );
            }
        }
    }
}

/// Fail-closed entry point for publishing an externally supplied (or tampered)
/// [`TerminationCert`] directly into `table` and `dag`.
///
/// Guarantees that neither [`PublishedEndingVerdict::AlwaysEnds`] nor
/// [`MemoryVerdict::StaticBytes`] is ever published unless
/// [`zed_verify::verify_termination_cert`] returns `Ok` on the canonical
/// round-tripped certificate.
pub fn publish_external_scc_cert(
    table: &mut RecEffectsTable,
    dag: &mut CompileDag,
    scc_id: u32,
    members: Vec<DefId>,
    verdicts: &[&DefTerminationVerdict],
    cert: TerminationCert,
) {
    publish_external_scc_impl(table, dag, scc_id, members, verdicts, cert, None);
}

/// Fail-closed entry point for publishing an externally supplied [`TerminationCert`]
/// with full `interner`-backed member-name and `exhaust_atom` identity binding.
pub fn publish_external_scc_cert_checked(
    table: &mut RecEffectsTable,
    dag: &mut CompileDag,
    scc_id: u32,
    members: Vec<DefId>,
    verdicts: &[&DefTerminationVerdict],
    cert: TerminationCert,
    interner: &Interner,
) {
    publish_external_scc_impl(table, dag, scc_id, members, verdicts, cert, Some(interner));
}

fn publish_external_scc_impl(
    table: &mut RecEffectsTable,
    dag: &mut CompileDag,
    scc_id: u32,
    members: Vec<DefId>,
    verdicts: &[&DefTerminationVerdict],
    cert: TerminationCert,
    interner: Option<&Interner>,
) {
    let span = verdicts.first().map_or_else(Span::synthetic, |v| v.span);
    let existing = map_defs_to_existing_effects_nodes(dag);
    let dag_node = ensure_scc_effects_node(dag, scc_id, &members, &existing, span);
    let mut state = PublishState::new();
    std::mem::swap(&mut state.table, table);
    state.publish_scc(scc_id, dag_node, members, verdicts, Some(cert), interner);
    std::mem::swap(&mut state.table, table);
}

/// Re-verifies every published SCC certificate directly against the elaborated
/// `ZirModule` using a single `O(V + E)` [`zed_verify::ZirTerminationContext`] and
/// callee-first [`zed_verify::VerifiedCalleeContext`], failing closed on any discrepancy.
///
/// Returns the number of SCCs downgraded during ZIR-bound verification.
pub fn reverify_rec_effects_against_zir(
    effects: &mut RecEffectsTable,
    module: &ZirModule,
    func_ids: &DenseMap<DefId, FuncId>,
    typed: &mut TypedUnit,
    interner: &Interner,
) -> usize {
    let (down_sccs, down_defs) =
        reverify_sccs_against_zir_module(effects, module, func_ids, interner);
    if !down_defs.is_empty() {
        enforce_verified_rec_effects_for_defs(typed, effects, interner, &down_defs);
    }
    down_sccs
}

pub(crate) fn downgrade_scc_for_zir_failure(
    defs: &mut FastHashMap<DefId, CompiledRecEffect>,
    scc: &mut VerifiedSccEffects,
    err: TerminationVerifyError,
) {
    scc.encoded_cert = None;
    scc.report = None;
    scc.verify_error = Some(err.clone());
    for &def_id in &scc.members {
        if let Some(eff) = defs.get_mut(&def_id) {
            eff.ending = PublishedEndingVerdict::Unproved {
                reason: None,
                verify_error: Some(err.clone()),
            };
            eff.call_bound = CallBound::Unbounded;
            eff.memory = MemoryVerdict::Unbounded;
            eff.cert_digest = None;
            eff.verified_report = None;
        }
    }
}
