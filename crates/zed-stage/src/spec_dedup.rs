//! Two-level canonical specialization sharing (`SpecDedupTable` and
//! [`CanonicalSpecHash`]) per `design/05-compilation-and-runtime/02-interleaved-check-pe-dag.md`
//! (§2.10(4), §3.3(3)).
//!
//! Level 1 ([`crate::spec`]) memoizes specializations pre-evaluation by
//! `(DefId, SpecKey)`. Level 2 (this module) folds each specialized clone into
//! residual RVSDG ZIR with constant substitution, dead-branch splicing, and
//! dead-parameter elimination, computes the α-invariant BLAKE3 content hash
//! `CanonicalSpecHash(R) = BLAKE3(DOM_SPEC_RESIDUAL || AlphaInvZir(R) || CanonicalFacts(R))`,
//! merges identical residual specializations onto a single shared
//! [`CanonicalSpecId`], and emits a compact validated [`ResidualZir`] with
//! zero duplicated specialized functions.

#![forbid(unsafe_code)]

mod emit;
mod emit_copy;
mod fold;
mod fold_driver;
mod fold_else;
mod fold_ops;
mod fold_proj;
mod fold_regions;
mod hash;
mod hash_plan;
mod meta;
mod rec_cert;
mod rec_cert_proj;

use zed_check::TypedUnit;
use zed_check::cone::KnownFacts;
use zed_check::effects::{ExternalEffects, FactSummary};
use zed_ds::DenseMap;
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_syntax::ParseOutput;
use zed_syntax::ast::{AstArena, DeclId, ExprId};
use zed_zir::{ConstVal, FuncId, ZirModule};

use crate::rec_effects::RecEffectsTable;
use crate::residual::ResidualZir;
use crate::spec::{SpecId, SpecKey, SpecializedUnit};
use crate::unit_env::ElabFoldOut;
use crate::{StageError, StageLimits};

/// Explicit domain-separation prefix for [`CanonicalSpecHash`] (`design/05-02 §2.10(4)`).
pub const DOM_SPEC_RESIDUAL: &[u8] = b"zed.spec.residual.v1";

const TAG_LOCAL_FACTS: u8 = 0x71;
const TAG_CANON_SPEC: u8 = 0x72;

/// Post-deduplication canonical specialization handle (`design/05-02 §2.10(4)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CanonicalSpecId {
    /// Canonical unspecialized top-level function definition.
    Base(DefId),
    /// Deduplicated shared specialized function (`0..shared_count`).
    Shared(u32),
}

/// α-invariant BLAKE3-256 content hash of a folded residual specialization and
/// its settled canonical fact summary (`design/05-02 §2.10(4)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CanonicalSpecHash(pub Digest);

impl CanonicalSpecHash {
    /// Returns the underlying 32-byte BLAKE3 [`Digest`].
    #[must_use]
    pub const fn as_digest(self) -> Digest {
        self.0
    }

    /// Returns the canonical hash as a 32-byte array reference.
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        self.0.as_bytes()
    }
}

/// Settled metadata for one canonical specialization entry in [`SpecDedupTable`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecDedupEntry {
    /// Canonical identifier (`Base(def)` or `Shared(idx)`).
    pub id: CanonicalSpecId,
    /// Post-fold `CanonicalSpecHash(R)`.
    pub hash: CanonicalSpecHash,
    /// Canonical fact-summary digest (`CanonicalFacts(R)`).
    pub fact_digest: Digest,
    /// Representative source function [`DefId`].
    pub source_def: DefId,
    /// Emitted [`FuncId`] in [`ResidualZir::residual_module`], if emitted.
    pub zir_func: Option<FuncId>,
    /// Original parameter indices preserved on the representative function.
    pub surviving_params: Vec<usize>,
    /// Settled live-path external effects.
    pub effects: ExternalEffects,
    /// Settled live-path unified fact summary (effects, taints, grants, facets).
    pub facts: FactSummary,
    /// Whether the source definition is annotated `@cryptosafe`.
    pub is_cryptosafe: bool,
    /// Whether the source definition is annotated `@sanitizer` (clears incoming taints).
    pub is_sanitizer: bool,
    /// All Level-1 [`SpecKey`]s unified onto this canonical entry.
    pub merged_keys: Vec<SpecKey>,
    /// All pre-dedup [`SpecId::Clone`] indices unified onto this canonical entry.
    pub merged_clones: Vec<u32>,
}

/// Two-level content-addressed specialization deduplication table with `O(1)`
/// zero-allocation lookup and incremental early-cutoff queries.
#[derive(Clone, Debug, Default)]
pub struct SpecDedupTable {
    pub(crate) shared_entries: Vec<SpecDedupEntry>,
    pub(crate) base_entries: FastHashMap<DefId, SpecDedupEntry>,
    pub(crate) key_to_canonical: FastHashMap<SpecKey, CanonicalSpecId>,
    pub(crate) clone_to_canonical: Vec<CanonicalSpecId>,
    pub(crate) hash_to_canonical: FastHashMap<CanonicalSpecHash, CanonicalSpecId>,
}

impl SpecDedupTable {
    /// Zero-allocation `O(1)` lookup by Level-1 [`SpecKey`].
    #[must_use]
    pub fn lookup_key(&self, key: SpecKey) -> Option<CanonicalSpecId> {
        self.key_to_canonical.get(&key).copied()
    }

    /// Zero-allocation `O(1)` lookup from pre-dedup [`SpecId`] to [`CanonicalSpecId`].
    #[must_use]
    pub fn lookup_spec(&self, spec_id: SpecId) -> Option<CanonicalSpecId> {
        match spec_id {
            SpecId::Base(def) => self.base_entries.get(&def).map(|e| e.id),
            SpecId::Clone(idx) => self.clone_to_canonical.get(idx as usize).copied(),
        }
    }

    /// Zero-allocation `O(1)` lookup by Level-2 [`CanonicalSpecHash`].
    #[must_use]
    pub fn lookup_hash(&self, hash: CanonicalSpecHash) -> Option<CanonicalSpecId> {
        self.hash_to_canonical.get(&hash).copied()
    }

    /// Zero-allocation `O(1)` entry lookup for a [`CanonicalSpecId`].
    #[must_use]
    pub fn entry(&self, id: CanonicalSpecId) -> Option<&SpecDedupEntry> {
        match id {
            CanonicalSpecId::Shared(idx) => self.shared_entries.get(idx as usize),
            CanonicalSpecId::Base(def) => self.base_entries.get(&def),
        }
    }

    /// Zero-allocation `O(1)` lookup of [`CanonicalSpecHash`] for `id`.
    #[must_use]
    pub fn canonical_hash(&self, id: CanonicalSpecId) -> Option<CanonicalSpecHash> {
        self.entry(id).map(|e| e.hash)
    }

    /// Zero-allocation `O(1)` lookup of the settled canonical fact digest for `id`.
    #[must_use]
    pub fn fact_digest(&self, id: CanonicalSpecId) -> Option<Digest> {
        self.entry(id).map(|e| e.fact_digest)
    }

    /// Returns all unique shared specialization entries in deterministic topological order.
    #[must_use]
    pub fn shared_entries(&self) -> &[SpecDedupEntry] {
        &self.shared_entries
    }

    /// Returns the number of unique emitted [`CanonicalSpecId::Shared`] entries.
    #[must_use]
    pub fn shared_count(&self) -> usize {
        self.shared_entries.len()
    }

    /// Returns the number of recorded base function entries.
    #[must_use]
    pub fn base_count(&self) -> usize {
        self.base_entries.len()
    }

    /// Returns `true` when zero shared specializations were registered.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.shared_entries.is_empty()
    }

    /// Returns the total number of canonical shared entries.
    #[must_use]
    pub fn len(&self) -> usize {
        self.shared_entries.len()
    }
}

/// Complete post-deduplication specialization summary for one compilation unit.
#[derive(Clone, Debug, Default)]
pub struct DeduplicatedSpecUnit {
    /// Two-level content-addressed deduplication table.
    pub table: SpecDedupTable,
    /// Post-deduplication call-site target mapping `(enclosing_canonical, call_expr) -> target`.
    pub callsite_targets: FastHashMap<(Option<CanonicalSpecId>, ExprId), CanonicalSpecId>,
    /// Mapping from every canonical specialization (base or shared) to its emitted [`FuncId`].
    pub canonical_to_func: FastHashMap<CanonicalSpecId, FuncId>,
    /// Number of pre-dedup `SpecId::Clone` entries before Level-2 merging.
    pub clones_before: usize,
    /// Number of unique `CanonicalSpecId::Shared` functions emitted after merging.
    pub shared_after: usize,
    /// Number of duplicate specialized clones eliminated (`clones_before - shared_after`).
    pub duplicates_eliminated: usize,
    /// Number of dead specialized parameters eliminated across emitted shared functions.
    pub dead_params_eliminated: usize,
}

impl DeduplicatedSpecUnit {
    /// Zero-allocation `O(1)` lookup of the emitted [`FuncId`] for `id`.
    #[must_use]
    pub fn zir_func(&self, id: CanonicalSpecId) -> Option<FuncId> {
        self.canonical_to_func.get(&id).copied()
    }

    /// Zero-allocation `O(1)` lookup of the deduplicated call-site target.
    #[must_use]
    pub fn callsite_target(
        &self,
        caller: Option<CanonicalSpecId>,
        call_expr: ExprId,
    ) -> Option<CanonicalSpecId> {
        self.callsite_targets.get(&(caller, call_expr)).copied()
    }
}

/// Immutable inputs required by [`deduplicate_specializations`].
pub struct SpecDedupInput<'a> {
    /// Immutable `PreSpecZir` module (unmodified by specialization).
    pub pre_spec: &'a ZirModule,
    /// Mapping from top-level [`DefId`]s to base `PreSpecZir` [`FuncId`]s.
    pub func_ids: &'a DenseMap<DefId, FuncId>,
    /// Pre-deduplication base [`ResidualZir`] (`pre_spec_hash` and `side_table` preserved).
    pub base_residual: &'a ResidualZir,
    /// Level-1 call-site specialization state from [`crate::spec::specialize_unit`].
    pub spec: &'a SpecializedUnit,
    /// Parsed AST arena for span and annotation lookup.
    pub ast: &'a AstArena,
    /// Top-level declaration handles of the compilation unit.
    pub top_decls: &'a [DeclId],
    /// Name resolution output for the unit.
    pub resolved: &'a ResolvedUnit,
    /// Checked unit metadata (including termination/fuel verdicts).
    pub typed: &'a TypedUnit,
    /// Settled zero-arg compile-time function constants.
    pub settled_fn_consts: &'a FastHashMap<FuncId, ConstVal>,
    /// Functions excluded from compile-time direct folding (e.g. `@fuel(n)`).
    pub extra_impure: &'a [FuncId],
}

/// `O(1)` zero-allocation incremental early-cutoff predicate (`design/05-02 §2.10(5)(3)`).
///
/// Returns `false` iff both entries exist with identical [`CanonicalSpecHash`]
/// and canonical fact digest (or both are absent), allowing `DirtyConeEngine`
/// to cut off invalidation in `O(1)` without re-checking downstream callers.
#[must_use]
pub fn spec_changed(prev: Option<&SpecDedupEntry>, next: Option<&SpecDedupEntry>) -> bool {
    match (prev, next) {
        (Some(a), Some(b)) => a.hash != b.hash || a.fact_digest != b.fact_digest,
        (None, None) => false,
        _ => true,
    }
}

/// `O(1)` zero-allocation early-cutoff check between two [`SpecDedupTable`]
/// revisions for a Level-1 [`SpecKey`].
#[must_use]
pub fn key_spec_changed(prev: &SpecDedupTable, next: &SpecDedupTable, key: SpecKey) -> bool {
    let a = prev.lookup_key(key).and_then(|id| prev.entry(id));
    let b = next.lookup_key(key).and_then(|id| next.entry(id));
    spec_changed(a, b)
}

/// `O(1)` zero-allocation early-cutoff check between two [`SpecDedupTable`]
/// revisions for explicit [`CanonicalSpecId`] handles.
#[must_use]
pub fn canonical_spec_changed(
    prev: &SpecDedupTable,
    next: &SpecDedupTable,
    prev_id: CanonicalSpecId,
    next_id: CanonicalSpecId,
) -> bool {
    spec_changed(prev.entry(prev_id), next.entry(next_id))
}

/// Computes an interning-order-independent canonical BLAKE3 digest over a
/// specialization's local semantic facts (`ExternalEffects`, sorted UTF-8
/// taints, capability grants, facets, `@cryptosafe`, `@sanitizer`, and
/// `@fuel` bound).
#[must_use]
pub fn hash_canonical_facts(
    effects: ExternalEffects,
    facts: &FactSummary,
    is_cryptosafe: bool,
    is_sanitizer: bool,
    fuel_limit: Option<u64>,
    interner: &Interner,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_LOCAL_FACTS);
    h.write_bool(effects.reads_external);
    h.write_bool(effects.writes_external);
    h.write_bool(facts.effects.reads_external);
    h.write_bool(facts.effects.writes_external);
    h.write_bool(facts.reads_order_dependent_external);
    h.write_bool(facts.writes_non_keypath_external);
    h.write_bool(is_cryptosafe);
    h.write_bool(is_sanitizer);
    h.write_option(fuel_limit.as_ref(), |h, &lim| h.write_u64(lim));
    write_canonical_syms(&mut h, &facts.taints, interner);
    write_canonical_syms(&mut h, &facts.capability_grants, interner);
    write_canonical_syms(&mut h, &facts.facets, interner);
    h.finish()
}

/// Combines `DOM_SPEC_RESIDUAL`, `AlphaInvZir(R)`, and `CanonicalFacts(R)` into
/// the normative Level-2 [`CanonicalSpecHash`].
#[must_use]
pub fn compute_canonical_spec_hash(
    alpha_zir_digest: Digest,
    canonical_facts_digest: Digest,
) -> CanonicalSpecHash {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_CANON_SPEC);
    h.write_bytes(DOM_SPEC_RESIDUAL);
    h.write_digest(alpha_zir_digest);
    h.write_digest(canonical_facts_digest);
    CanonicalSpecHash(h.finish())
}

/// Performs Level-2 post-fold canonical deduplication in strictly `O(V + E)`
/// time under explicit `limits`, returning the compact deduplicated
/// [`ResidualZir`] and [`DeduplicatedSpecUnit`].
pub fn deduplicate_specializations(
    input: &SpecDedupInput<'_>,
    limits: StageLimits,
    interner: &mut Interner,
) -> Result<(ResidualZir, DeduplicatedSpecUnit), StageError> {
    deduplicate_with_rec_effects(input, limits, None, interner)
}

fn collapse_policy_clones(
    preserve_base: &mut [bool],
    clones: impl IntoIterator<Item = usize>,
) -> bool {
    let mut progressed = false;
    for ci in clones {
        if let Some(slot) = preserve_base.get_mut(ci)
            && !*slot
        {
            *slot = true;
            progressed = true;
        }
    }
    progressed
}

fn deduplicate_with_rec_effects(
    input: &SpecDedupInput<'_>,
    limits: StageLimits,
    mut rec_effects: Option<&mut RecEffectsTable>,
    interner: &mut Interner,
) -> Result<(ResidualZir, DeduplicatedSpecUnit), StageError> {
    const MAX_POLICY_ITERS: usize = 16;
    if input.spec.specs.is_empty() {
        return Ok((input.base_residual.clone(), DeduplicatedSpecUnit::default()));
    }
    let mut policy = rec_cert::initial_rec_policy(input, rec_effects.as_deref());
    let mut attempt = 0usize;
    loop {
        let cand = fold::build_candidate_module(input, limits, &policy, interner)?;
        let unsafe_fueled = rec_cert::find_unsafe_fueled_clones(
            input,
            &cand.module,
            &cand.clone_cand_fids,
            &policy.fueled_defs,
        );
        if !unsafe_fueled.is_empty() {
            let progressed = collapse_policy_clones(
                &mut policy.preserve_base,
                cand.unsimplified_clones.into_iter().chain(unsafe_fueled),
            );
            if !progressed || attempt >= MAX_POLICY_ITERS {
                return Ok((input.base_residual.clone(), DeduplicatedSpecUnit::default()));
            }
            attempt += 1;
            continue;
        }
        if !cand.unsimplified_clones.is_empty()
            && attempt < MAX_POLICY_ITERS
            && collapse_policy_clones(
                &mut policy.preserve_base,
                cand.unsimplified_clones.iter().copied(),
            )
        {
            attempt += 1;
            continue;
        }
        let plan = hash::compute_dedup_plan(input, &cand, interner)?;
        let base_count = cand.base_count;
        let (res, dedup) = emit::emit_deduplicated_residual(input, &cand, plan, interner)?;
        drop(cand);
        let Some(fx) = rec_effects.as_deref_mut() else {
            return crate::tree_shake::shake_deduplicated_residual(res, dedup);
        };
        let failed = rec_cert::certify_specialized_rec_sccs(
            input.func_ids,
            base_count,
            &dedup,
            &res.residual_module,
            fx,
            interner,
        );
        if failed.is_empty() {
            return crate::tree_shake::shake_deduplicated_residual(res, dedup);
        }
        let progressed = collapse_policy_clones(&mut policy.preserve_base, failed);
        if !progressed || attempt >= MAX_POLICY_ITERS {
            return Ok((input.base_residual.clone(), DeduplicatedSpecUnit::default()));
        }
        attempt += 1;
    }
}

pub(crate) fn apply_staged(
    unit: (&ParseOutput, &ResolvedUnit, &TypedUnit, &SpecializedUnit),
    consts: (&KnownFacts, &FastHashMap<DefId, ConstVal>, StageLimits),
    folded_and_fx: (&mut ElabFoldOut, &mut RecEffectsTable),
    interner: &mut Interner,
) -> Result<DeduplicatedSpecUnit, StageError> {
    let (parsed, resolved, typed, spec) = unit;
    let (known, settled_zero_arg, limits) = consts;
    let (folded, rec_effects) = folded_and_fx;
    if spec.specs.is_empty() {
        return Ok(DeduplicatedSpecUnit::default());
    }
    let (Some(elab), Some(base_res)) = (folded.elaborated.as_ref(), folded.residual.as_ref())
    else {
        return Ok(DeduplicatedSpecUnit::default());
    };
    let mut settled_fn_consts: FastHashMap<FuncId, ConstVal> = FastHashMap::default();
    for (&def_id, val) in known.const_defs.iter().chain(settled_zero_arg.iter()) {
        if let Some(&fid) = elab.func_ids.get(def_id) {
            settled_fn_consts.insert(fid, val.clone());
        }
    }
    let mut fuel_impure: Vec<FuncId> = Vec::new();
    for (&def_id, verdict) in &typed.termination_table().verdicts {
        if verdict.fuel_limit.is_some()
            && let Some(&fid) = elab.func_ids.get(def_id)
        {
            fuel_impure.push(fid);
        }
    }
    let input = SpecDedupInput {
        pre_spec: &elab.module,
        func_ids: &elab.func_ids,
        base_residual: base_res,
        spec,
        ast: &parsed.arena,
        top_decls: &parsed.top_decls,
        resolved,
        typed,
        settled_fn_consts: &settled_fn_consts,
        extra_impure: &fuel_impure,
    };
    let (new_res, dedup) =
        deduplicate_with_rec_effects(&input, limits, Some(rec_effects), interner)?;
    folded.residual = Some(new_res);
    Ok(dedup)
}

fn write_canonical_syms(h: &mut Hasher, syms: &[SymId], interner: &Interner) {
    if syms.is_empty() {
        h.write_u64(0);
        return;
    }
    let mut names: Vec<(&str, u32)> = syms
        .iter()
        .map(|&s| (interner.resolve(s).unwrap_or(""), s.0))
        .collect();
    names.sort_unstable();
    names.dedup_by(|a, b| a.0 == b.0 && !a.0.is_empty());
    h.write_u64(names.len() as u64);
    for (text, raw) in names {
        if text.is_empty() {
            h.write_tag(0);
            h.write_u32(raw);
        } else {
            h.write_tag(1);
            h.write_str(text);
        }
    }
}
