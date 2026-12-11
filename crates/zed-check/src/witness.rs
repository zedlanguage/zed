//! Surface key-map witness checking, deterministic BLAKE3 [`InjectivityCertificate`]
//! synthesis, `@injective` annotation collection, and `TypeId -> KeyDomain` lowering
//! (`R3-02a`).

use zed_diag::DiagDoc;
use zed_domains::{
    CatalogEntry, CollisionCounterexample, FacetProofGrade, INJECTIVITY_CATALOG_VERSION,
    InjectivityOutcome, InjectivityRefusal, InjectivityWitness, KeyDomain, KeyExpr,
    check_injective,
};
use zed_hash::{ContentAddress, FastHashMap};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, DeclId, Expr, ExprId};
use zed_types::{TypeArena, TypeId};

mod algebra;
mod body_verify;
mod cert;
mod diag;
mod domain;
mod extract;
mod extract_opaque;
mod piecewise_ast;
mod swizzle;
mod swizzle_ops;

pub(crate) use body_verify::{
    BodyInjectiveVerdict, scan_single_decl_injective, verify_ast_injective_claim_with,
};

pub(crate) use cert::{
    canonical_verified_call_key, collect_canonical_tables, hash_witness_with_interner_and_targets,
    hash_witness_with_tables, stable_verified_call_id,
};
pub use cert::{hash_witness_certificate, hash_witness_certificate_with_interner};
pub use diag::{
    E_REMAP_COLLISION, E_REMAP_UNPROVED_INJECTIVE, build_collision_diag, build_refusal_diag,
    catalog_entry_name, format_witness_val,
};
pub use domain::type_to_key_domain;

use diag::{build_collision_diag_for_key, build_refusal_diag_for_key};
use domain::{build_coord_domains, collision_key_inhabits_params};
pub(crate) use extract::extract_key_expr;

/// Declared `@injective` metadata for a callable definition (Catalog Entry 9).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InjectiveFnInfo {
    /// Definition handle of the callable.
    pub def_id: DefId,
    /// Interned function name.
    pub name: SymId,
    /// Proof grade backing the `@injective` claim.
    pub grade: FacetProofGrade,
    /// Whether the callable is also known bijective.
    pub bijective: bool,
}

/// Declared `unique` field metadata on a record/struct type (Catalog Entry 9).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UniqueFieldInfo {
    /// Field name symbol.
    pub field: SymId,
    /// Proof grade backing the `unique` claim.
    pub grade: FacetProofGrade,
    /// True for `#transactional` store unique constraints surfacing `| #collision`.
    pub transactional: bool,
}

/// Explicit read-only context passed into surface key-map witness checking.
pub struct WitnessContext<'a> {
    /// Parsed AST arena.
    pub ast: &'a AstArena,
    /// Resolved symbol table.
    pub resolved: &'a ResolvedUnit,
    /// Symbol interner.
    pub interner: &'a Interner,
    /// Interned semantic type arena.
    pub arena: &'a TypeArena,
    /// Ordered source key parameters `(sym, def_id, ty)` (coordinates `0..d`).
    pub key_params: Vec<(SymId, Option<DefId>, TypeId)>,
    /// Optional entry-value parameter `(sym, def_id)` in `(k, v) -> k'`.
    pub value_param: Option<(SymId, Option<DefId>)>,
    /// Known `@injective`-annotated callables keyed by [`DefId`].
    pub injective_fns: FastHashMap<DefId, InjectiveFnInfo>,
    /// Known `unique` field projections keyed by `(receiver_ty, field_sym)`.
    pub unique_fields: FastHashMap<(TypeId, SymId), UniqueFieldInfo>,
}

/// Borrowed inputs for [`check_key_lambda`].
pub struct LambdaCheckInputs<'a> {
    /// Parsed AST arena.
    pub ast: &'a AstArena,
    /// Resolved symbol table.
    pub resolved: &'a ResolvedUnit,
    /// Symbol interner.
    pub interner: &'a Interner,
    /// Semantic type arena.
    pub arena: &'a TypeArena,
    /// Known `@injective` functions.
    pub injective_fns: FastHashMap<DefId, InjectiveFnInfo>,
    /// Known `unique` fields.
    pub unique_fields: FastHashMap<(TypeId, SymId), UniqueFieldInfo>,
    /// Optional source slice for span-attached surface repair synthesis.
    pub source: Option<&'a str>,
}

/// Spec-versioned, content-addressed injectivity certificate ready for
/// `remap-check`, `remap-zir`, and independent `zed-verify` replay.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct InjectivityCertificate {
    /// Spec catalog version ([`INJECTIVITY_CATALOG_VERSION`]).
    pub catalog_version: u32,
    /// Verified structural injectivity witness.
    pub witness: InjectivityWitness,
    /// Framed BLAKE3-256 certificate digest (`Domain::Cert`).
    pub digest: ContentAddress,
    /// Sorted `(SymId.0, spelling)` table for symbol-bearing details in `witness`.
    pub(crate) canonical_syms: Vec<(u32, String)>,
    /// Sorted `(target_id, canonical_key)` table for `@injective` calls in `witness`.
    pub(crate) canonical_targets: Vec<(u32, String)>,
}

impl InjectivityCertificate {
    /// Wraps a verified [`InjectivityWitness`] with its canonical BLAKE3 digest.
    #[must_use]
    pub fn from_witness(witness: InjectivityWitness) -> Self {
        let digest = hash_witness_certificate(&witness);
        Self {
            catalog_version: witness.catalog_version,
            witness,
            digest,
            canonical_syms: Vec::new(),
            canonical_targets: Vec::new(),
        }
    }

    /// Wraps a verified [`InjectivityWitness`] with an interner-independent
    /// BLAKE3 digest resolved through `interner`.
    #[must_use]
    pub fn from_witness_with_interner(witness: InjectivityWitness, interner: &Interner) -> Self {
        Self::from_witness_resolved(witness, interner, &[])
    }

    /// Wraps a verified [`InjectivityWitness`] with canonical symbol spellings
    /// and `@injective` target keys resolved through `interner`.
    #[must_use]
    pub(crate) fn from_witness_resolved(
        witness: InjectivityWitness,
        interner: &Interner,
        extracted_targets: &[(u32, String)],
    ) -> Self {
        let (canonical_syms, canonical_targets) =
            collect_canonical_tables(&witness, interner, extracted_targets);
        let digest = hash_witness_with_tables(&witness, &canonical_syms, &canonical_targets);
        Self {
            catalog_version: witness.catalog_version,
            witness,
            digest,
            canonical_syms,
            canonical_targets,
        }
    }

    /// Recomputes and verifies that `self.digest` matches `self.witness`.
    #[must_use]
    pub fn verify_digest(&self) -> bool {
        self.catalog_version == self.witness.catalog_version
            && self.catalog_version == INJECTIVITY_CATALOG_VERSION
            && hash_witness_with_tables(
                &self.witness,
                &self.canonical_syms,
                &self.canonical_targets,
            ) == self.digest
    }

    /// Recomputes and verifies `self.digest` directly against canonical symbol
    /// spellings from `interner`.
    #[must_use]
    pub fn verify_digest_with_interner(&self, interner: &Interner) -> bool {
        self.catalog_version == self.witness.catalog_version
            && self.catalog_version == INJECTIVITY_CATALOG_VERSION
            && hash_witness_with_interner_and_targets(
                &self.witness,
                interner,
                &self.canonical_targets,
            ) == self.digest
    }

    /// Returns `true` iff the underlying witness proves an affine key map safe
    /// for linear stride-stepping passes (false for non-diagonal Entry 10 swizzles).
    #[must_use]
    pub fn is_affine(&self) -> bool {
        self.witness.is_affine()
    }
}

/// Outcome of checking a surface key-map expression or lambda against the
/// fixed 9-entry injectivity catalog.
#[derive(Clone, Debug)]
pub enum KeyMapCheckResult {
    /// Key map proved injective with a content-addressed certificate.
    Certified(InjectivityCertificate),
    /// Concrete counterexample proved a key collision, with a 4-part diagnostic.
    Collision {
        /// Verified concrete collision pair.
        counterexample: CollisionCounterexample,
        /// Structured diagnostic with closed repair menu.
        diag: DiagDoc,
    },
    /// Key map deterministically refused outside the 9-entry catalog.
    Refused {
        /// Structural refusal details.
        refusal: InjectivityRefusal,
        /// Structured diagnostic with closed repair menu.
        diag: DiagDoc,
    },
}

/// Checks a key-mapping expression `key_expr` under `ctx`, producing either a
/// verified [`InjectivityCertificate`], a concrete collision with diagnostic,
/// or a deterministic structural refusal with diagnostic.
#[must_use]
pub fn check_key_map_expr(
    ctx: &WitnessContext<'_>,
    key_expr: ExprId,
    site_span: Span,
    source: Option<&str>,
) -> KeyMapCheckResult {
    let (domains, all_exact) = build_coord_domains(ctx);
    let (expr, targets) =
        if let Some(swiz) = swizzle::try_extract_bit_swizzle(ctx, key_expr, &domains) {
            (swiz, Vec::new())
        } else {
            extract_key_expr(ctx, key_expr)
        };
    evaluate_extracted(ctx, &expr, &targets, &domains, all_exact, site_span, source)
}

/// Checks an ordered list of key-level expressions (plus optional trailing
/// input coordinate indices for reduced `as`/`into` truncation) against the
/// injectivity catalog without synthetic source reparsing.
#[must_use]
pub(crate) fn check_key_map_exprs(
    ctx: &WitnessContext<'_>,
    exprs: &[ExprId],
    extra_coords: &[usize],
    site_span: Span,
    source: Option<&str>,
) -> KeyMapCheckResult {
    if exprs.len() == 1 && extra_coords.is_empty() {
        return check_key_map_expr(ctx, exprs[0], site_span, source);
    }
    let (domains, all_exact) = build_coord_domains(ctx);
    let mut parts = Vec::with_capacity(exprs.len() + extra_coords.len());
    let mut targets = Vec::new();
    for &eid in exprs {
        let (e, ts) = if let Some(swiz) = swizzle::try_extract_bit_swizzle(ctx, eid, &domains) {
            (swiz, Vec::new())
        } else {
            extract_key_expr(ctx, eid)
        };
        parts.push(e);
        targets.extend(ts);
    }
    for &coord in extra_coords {
        parts.push(KeyExpr::Coord(u32::try_from(coord).unwrap_or(u32::MAX)));
    }
    let tup = KeyExpr::Tuple(parts);
    evaluate_extracted(ctx, &tup, &targets, &domains, all_exact, site_span, source)
}

/// Checks a surface key-map lambda `k -> body` or `(k, v) -> body` given the
/// source key type `key_ty`.
#[must_use]
pub fn check_key_lambda(
    inputs: LambdaCheckInputs<'_>,
    lambda_expr: ExprId,
    key_ty: TypeId,
) -> KeyMapCheckResult {
    check_key_lambda_impl(inputs, lambda_expr, key_ty, None)
}

/// Checks a surface key-map lambda using an `O(1)` pre-indexed `(SymId, Span) -> DefId` table.
#[must_use]
pub(crate) fn check_key_lambda_indexed(
    inputs: LambdaCheckInputs<'_>,
    lambda_expr: ExprId,
    key_ty: TypeId,
    binder_defs: &FastHashMap<(SymId, Span), DefId>,
) -> KeyMapCheckResult {
    check_key_lambda_impl(inputs, lambda_expr, key_ty, Some(binder_defs))
}

fn check_key_lambda_impl(
    inputs: LambdaCheckInputs<'_>,
    lambda_expr: ExprId,
    key_ty: TypeId,
    binder_defs: Option<&FastHashMap<(SymId, Span), DefId>>,
) -> KeyMapCheckResult {
    let site_span = inputs
        .ast
        .expr_span(lambda_expr)
        .unwrap_or_else(Span::synthetic);
    let Some(Expr::Lambda { params, body }) = inputs.ast.expr(lambda_expr) else {
        let refusal = InjectivityRefusal {
            nearest_entry: CatalogEntry::Identity,
            domain_refusal: None,
            reason: "expected a key-mapping lambda expression".to_string(),
            repair_hint: "pass a lambda `k -> ...` or `(k, v) -> ...`",
        };
        let diag = build_refusal_diag_for_key(site_span, &refusal, inputs.source, None);
        return KeyMapCheckResult::Refused { refusal, diag };
    };
    let mut key_params = Vec::new();
    let mut value_param = None;
    let lookup_def = |name: SymId, span: Span| match binder_defs {
        Some(idx) => idx.get(&(name, span)).copied(),
        None => find_param_def(inputs.resolved, name, span),
    };
    if let Some(first) = params.first() {
        let def_id = lookup_def(first.name, first.span);
        key_params.push((first.name, def_id, key_ty));
    }
    if let Some(second) = params.get(1) {
        let def_id = lookup_def(second.name, second.span);
        value_param = Some((second.name, def_id));
    }
    let body_span = inputs.ast.expr_span(*body).unwrap_or(site_span);
    let ctx = WitnessContext {
        ast: inputs.ast,
        resolved: inputs.resolved,
        interner: inputs.interner,
        arena: inputs.arena,
        key_params,
        value_param,
        injective_fns: inputs.injective_fns,
        unique_fields: inputs.unique_fields,
    };
    check_key_map_expr(&ctx, *body, body_span, inputs.source)
}

pub(crate) fn resolved_expr_def(resolved: &ResolvedUnit, eid: ExprId) -> Option<DefId> {
    match resolved.expr_resolution(eid) {
        Some(Resolution::Single(def_id)) => Some(*def_id),
        _ => None,
    }
}

fn find_param_def(resolved: &ResolvedUnit, name: SymId, span: Span) -> Option<DefId> {
    resolved
        .defs
        .iter_enumerated()
        .find(|(_, d)| d.name == name && d.span == span)
        .map(|(id, _)| id)
}

fn format_key_params_label(ctx: &WitnessContext<'_>) -> Option<String> {
    match ctx.key_params.len() {
        0 => None,
        1 => ctx
            .interner
            .resolve(ctx.key_params[0].0)
            .map(str::to_string),
        _ => {
            let names: Vec<&str> = ctx
                .key_params
                .iter()
                .filter_map(|(sym, _, _)| ctx.interner.resolve(*sym))
                .collect();
            (!names.is_empty()).then(|| format!("({})", names.join(", ")))
        }
    }
}

fn key_param_constraints(ctx: &WitnessContext<'_>) -> Vec<String> {
    let mut out = Vec::new();
    for &(sym, _, ty) in &ctx.key_params {
        if crate::diag_constraints::is_refined_domain_type(ctx.arena, ty)
            && let Some(name) = ctx.interner.resolve(sym)
        {
            out.push(format!(
                "{name}: {}",
                zed_types::format_type(ctx.arena, ctx.interner, ty)
            ));
        }
    }
    out
}

fn evaluate_extracted(
    ctx: &WitnessContext<'_>,
    expr: &KeyExpr,
    targets: &[(u32, String)],
    domains: &[KeyDomain],
    all_exact: bool,
    site_span: Span,
    source: Option<&str>,
) -> KeyMapCheckResult {
    let key_label = format_key_params_label(ctx);
    match check_injective(expr, domains) {
        InjectivityOutcome::Proven(witness) => KeyMapCheckResult::Certified(
            InjectivityCertificate::from_witness_resolved(witness, ctx.interner, targets),
        ),
        InjectivityOutcome::Collision(counterexample) => {
            let valid_in_exact = all_exact
                || (collision_key_inhabits_params(ctx, &counterexample.first_key)
                    && collision_key_inhabits_params(ctx, &counterexample.second_key));
            if valid_in_exact {
                let diag = build_collision_diag_for_key(
                    site_span,
                    &counterexample,
                    ctx.interner,
                    source,
                    key_label.as_deref(),
                )
                .with_active_constraints(key_param_constraints(ctx));
                KeyMapCheckResult::Collision {
                    counterexample,
                    diag,
                }
            } else {
                let refusal = InjectivityRefusal {
                    nearest_entry: counterexample.nearest_entry,
                    domain_refusal: None,
                    reason: "over-approximated key type could not prove injectivity and candidate collision fell outside exact type".to_string(),
                    repair_hint: "narrow the key type, widen with `.group(...)`, or reduce with `><`",
                };
                let diag =
                    build_refusal_diag_for_key(site_span, &refusal, source, key_label.as_deref())
                        .with_active_constraints(key_param_constraints(ctx));
                KeyMapCheckResult::Refused { refusal, diag }
            }
        }
        InjectivityOutcome::Refused(refusal) => {
            let diag =
                build_refusal_diag_for_key(site_span, &refusal, source, key_label.as_deref())
                    .with_active_constraints(key_param_constraints(ctx));
            KeyMapCheckResult::Refused { refusal, diag }
        }
    }
}

/// Scans top-level declarations for `@injective` / `@bijective` / `@assume(#injective)`
/// annotations and builds an explicit lookup map keyed by [`DefId`].
///
/// Bare `@injective` / `@bijective` annotations are graded [`FacetProofGrade::Assumed`]
/// unless the declaration's body is mechanically verified injective (or bijective) by
/// the catalog verifier (`design/03-03 §3.2(9)`).
#[must_use]
pub fn collect_injective_annots(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
) -> FastHashMap<DefId, InjectiveFnInfo> {
    let mut out = FastHashMap::default();
    let mut binder_defs: Option<FastHashMap<(SymId, Span), DefId>> = None;
    let mut arena: Option<TypeArena> = None;
    for &root in top_decls {
        if let Some(info) =
            scan_single_decl_injective(ast, root, resolved, interner, &mut binder_defs, &mut arena)
        {
            out.insert(info.def_id, info);
        }
    }
    out
}
