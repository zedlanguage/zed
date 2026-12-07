//! Staged `@decides(Theory)` normalizer registry enforcing checker-stage
//! extension rules and proof-grade soundness law verification
//! (`decide(f).implies(eval(f, env))` at `Grade >= Proved`) before registration.

#![forbid(unsafe_code)]

use zed_check::facet::{CheckerStageProfile, check_extension_stage};
use zed_ds::Id;
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};
use zed_kernel::{BuiltinAtoms, TermArena, TermId};
use zed_span::Span;
use zed_verify::{BinOp, Grade, LawContext, LawId, ProofExpr, ReflectProc};

use super::kernel_exec::{EncodeTags, compute_kernel_term_digest};
use super::{DECIDES_PROC_HASH_TAG, DecidesError};

/// Dense `Copy` handle for a registered `@decides` normalizer in [`DecidesRegistry`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DecidesId(pub u32);

impl Id for DecidesId {
    #[inline]
    fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    #[inline]
    fn to_u32(self) -> u32 {
        self.0
    }
}

/// Execution strategy of a staged `@decides(Theory)` normalizer.
#[derive(Clone, Debug)]
pub enum DecidesNormalizerKind {
    /// Kernel-native reflection procedure verified directly via `ProofTerm::Reflect`.
    KernelReflect(ReflectProc),
    /// Witness-producing associative (+ optional identity) monoid normalizer
    /// emitting a `ProofTerm::Chain` of `ProofTerm::Rewrite` steps verified by `ProofKernel`.
    MonoidFlatten {
        /// Binary operation symbol (e.g. `add`, `mul`, `combine`).
        op: SymId,
        /// Optional zero-arity identity constant symbol (e.g. `zero`, `empty`).
        identity: Option<SymId>,
        /// Registered associativity law `op(op(a, b), c) == op(a, op(b, c))`.
        assoc_law: LawId,
        /// Optional left identity law `op(id, a) == a`.
        left_id_law: Option<LawId>,
        /// Optional right identity law `op(a, id) == a`.
        right_id_law: Option<LawId>,
        /// Optional `Tautology` reflection law for 0-step identical endpoints.
        tautology_law: Option<LawId>,
    },
    /// Witness-producing AC normalizer emitting a `ProofTerm::Chain` of
    /// `assoc`/`comm`/identity `ProofTerm::Rewrite` steps verified by `ProofKernel`.
    CommMonoidSort {
        /// Binary operation symbol.
        op: SymId,
        /// Optional zero-arity identity constant symbol.
        identity: Option<SymId>,
        /// Registered associativity law `op(op(a, b), c) == op(a, op(b, c))`.
        assoc_law: LawId,
        /// Registered commutativity law `op(a, b) == op(b, a)`.
        comm_law: LawId,
        /// Optional left identity law `op(id, a) == a`.
        left_id_law: Option<LawId>,
        /// Optional right identity law `op(a, id) == a`.
        right_id_law: Option<LawId>,
        /// Optional `Tautology` reflection law for 0-step identical endpoints.
        tautology_law: Option<LawId>,
    },
    /// Pure user-written `zed-kernel` decision procedure executed via metered
    /// kernel evaluation under `StageLimits(W, M)`.
    StagedKernelTerm {
        /// Arena containing the pure normalizer term.
        arena: TermArena,
        /// Root term evaluating to `Bool(true)` iff the reified formula holds.
        root: TermId,
        /// Binder receiving the reified formula encoding.
        input_var: SymId,
        /// Canonical BLAKE3 digest of the user normalizer body.
        body_digest: Digest,
        /// Pre-interned kernel built-in atoms (avoids mutating `Interner` during reflection).
        atoms: BuiltinAtoms,
        /// Pre-interned AST tag symbols for formula encoding.
        tags: Box<EncodeTags>,
    },
}

impl DecidesNormalizerKind {
    /// Builds a [`Self::StagedKernelTerm`] pre-interning all kernel built-in and
    /// formula-encoding atoms once up front and computing the canonical structural
    /// BLAKE3 digest of `(arena, root, input_var)` directly from the term itself.
    #[must_use]
    pub fn staged_kernel_term(
        arena: TermArena,
        root: TermId,
        input_var: SymId,
        interner: &mut Interner,
    ) -> Self {
        let body_digest =
            compute_kernel_term_digest(&arena, root, input_var, interner).unwrap_or(Digest::ZERO);
        let atoms = BuiltinAtoms::from_interner(interner);
        let tags = Box::new(EncodeTags::from_interner(interner));
        Self::StagedKernelTerm {
            arena,
            root,
            input_var,
            body_digest,
            atoms,
            tags,
        }
    }
}

/// Exact soundness-law binding `decide(f).implies(eval(f, env))` required for
/// every `@decides` normalizer (`design/04-06 §4.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SoundnessLawSpec {
    /// Law identifier registered inside [`zed_verify::LawContext`].
    pub law_id: LawId,
    /// Decision procedure symbol `decide`.
    pub decide_sym: SymId,
    /// Meaning function symbol `eval`.
    pub eval_sym: SymId,
    /// Universally quantified formula variable `f`.
    pub formula_var: SymId,
    /// Universally quantified environment variable `env`.
    pub env_var: SymId,
}

/// Registration input for one staged `@decides(Theory)` normalizer.
#[derive(Clone, Debug)]
pub struct DecidesSpec {
    /// Normalizer name.
    pub name: SymId,
    /// Interface-pinned BLAKE3 digest of the target theory (NEVER a model impl digest!).
    pub theory_interface_digest: Digest,
    /// Proof-grade soundness law `decide(f).implies(eval(f, env))`.
    pub soundness: SoundnessLawSpec,
    /// Checker-stage profile audited via [`zed_check::facet::check_extension_stage`].
    pub stage_profile: CheckerStageProfile,
    /// Concrete normalizer execution kind.
    pub kind: DecidesNormalizerKind,
    /// Declaration span.
    pub span: Span,
}

/// Validated, immutable `@decides` normalizer record stored in [`DecidesRegistry`].
#[derive(Clone, Debug)]
pub struct RegisteredDecides {
    /// Dense normalizer identifier.
    pub id: DecidesId,
    /// Normalizer name.
    pub name: SymId,
    /// Interface-pinned target theory digest.
    pub theory_interface_digest: Digest,
    /// Verified soundness law metadata.
    pub soundness: SoundnessLawSpec,
    /// Verified soundness law digest from [`LawContext`].
    pub soundness_law_digest: Digest,
    /// Verified proof grade (`>= Grade::Proved`).
    pub soundness_grade: Grade,
    /// Canonical `Domain::Cert` BLAKE3 digest placed into `ProofCacheKey::decides_digests`.
    pub decides_digest: Digest,
    /// Execution strategy.
    pub kind: DecidesNormalizerKind,
    /// Declaration span.
    pub span: Span,
}

/// Flat-arena registry of verified staged `@decides` normalizers.
#[derive(Clone, Debug, Default)]
pub struct DecidesRegistry {
    procs: Vec<RegisteredDecides>,
    by_name: FastHashMap<SymId, DecidesId>,
    by_theory: FastHashMap<Digest, Vec<DecidesId>>,
}

impl DecidesRegistry {
    /// Creates an empty `@decides` normalizer registry.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Number of registered normalizers.
    #[must_use]
    pub fn len(&self) -> usize {
        self.procs.len()
    }

    /// Returns `true` when zero normalizers are registered.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.procs.is_empty()
    }

    /// Looks up a registered normalizer by [`DecidesId`] in `O(1)` time with zero allocations.
    #[inline]
    #[must_use]
    pub fn get(&self, id: DecidesId) -> Option<&RegisteredDecides> {
        self.procs.get(id.index())
    }

    /// Looks up a registered normalizer by name in `O(1)` time with zero allocations.
    #[inline]
    #[must_use]
    pub fn lookup_by_name(&self, name: SymId) -> Option<DecidesId> {
        self.by_name.get(&name).copied()
    }

    /// Lists registered normalizers targeting `theory_interface_digest` in `O(1)` time.
    #[inline]
    #[must_use]
    pub fn for_theory(&self, theory_interface_digest: Digest) -> &[DecidesId] {
        self.by_theory
            .get(&theory_interface_digest)
            .map_or(&[], Vec::as_slice)
    }

    /// Validates and registers a staged `@decides(Theory)` normalizer.
    ///
    /// Enforces:
    /// 1. Checker-stage extension rules (`check_extension_stage`);
    /// 2. Soundness law `decide(f).implies(eval(f, env))` registered at
    ///    `grade >= Grade::Proved` in `law_ctx`;
    /// 3. Kernel reflection binding when `kind` is `KernelReflect(proc)`;
    /// 4. Interface-pinned canonical BLAKE3 `decides_digest`.
    ///
    /// # Errors
    /// Returns [`DecidesError`] on any profile, soundness, or duplicate violation.
    pub fn register(
        &mut self,
        spec: DecidesSpec,
        law_ctx: &LawContext,
        interner: &Interner,
    ) -> Result<DecidesId, DecidesError> {
        let name_str = interner.resolve(spec.name).unwrap_or("_").to_owned();
        if self.by_name.contains_key(&spec.name) {
            return Err(DecidesError::DuplicateNormalizer { name: name_str });
        }
        if let Err(diags) = check_extension_stage(&spec.stage_profile) {
            return Err(DecidesError::StageProfileRejected {
                name: name_str,
                diagnostics: diags.into_iter().map(|d| d.headline).collect(),
            });
        }
        let (soundness_grade, soundness_law_digest) = verify_soundness_law(
            spec.name,
            &name_str,
            &spec.soundness,
            &spec.kind,
            law_ctx,
            interner,
        )?;

        let id = DecidesId(u32::try_from(self.procs.len()).unwrap_or(u32::MAX));
        let decides_digest = compute_decides_digest(
            &name_str,
            spec.theory_interface_digest,
            soundness_law_digest,
            &spec.kind,
            interner,
        );
        let record = RegisteredDecides {
            id,
            name: spec.name,
            theory_interface_digest: spec.theory_interface_digest,
            soundness: spec.soundness,
            soundness_law_digest,
            soundness_grade,
            decides_digest,
            kind: spec.kind,
            span: spec.span,
        };
        self.by_name.insert(spec.name, id);
        self.by_theory
            .entry(spec.theory_interface_digest)
            .or_default()
            .push(id);
        self.procs.push(record);
        Ok(id)
    }
}

/// Re-verifies that `sound` in `law_ctx` has exact syntactic shape
/// `decide(f).implies(eval(f, env))` with both `f` and `env` quantified AND
/// proof-grade evidence (`>= Grade::Proved`), and verifies kernel / term
/// binding for `KernelReflect` and `StagedKernelTerm` normalizers.
pub(super) fn verify_soundness_law(
    spec_name: SymId,
    name: &str,
    sound: &SoundnessLawSpec,
    kind: &DecidesNormalizerKind,
    law_ctx: &LawContext,
    interner: &Interner,
) -> Result<(Grade, Digest), DecidesError> {
    let Some(law) = law_ctx.get(sound.law_id) else {
        return Err(DecidesError::SoundnessLawInvalid {
            name: name.to_owned(),
            detail: format!(
                "soundness law {:?} is not registered in `LawContext`",
                sound.law_id
            ),
        });
    };
    let grade_ok = match kind {
        DecidesNormalizerKind::KernelReflect(_) => law.grade() >= Grade::Proved,
        DecidesNormalizerKind::MonoidFlatten { .. }
        | DecidesNormalizerKind::CommMonoidSort { .. }
        | DecidesNormalizerKind::StagedKernelTerm { .. } => law.grade() == Grade::Proved,
    };
    if !grade_ok {
        return Err(DecidesError::SoundnessLawInvalid {
            name: name.to_owned(),
            detail: format!(
                "soundness law {:?} has grade {:?}, requiring == Grade::Proved for user normalizers",
                sound.law_id,
                law.grade()
            ),
        });
    }
    if sound.formula_var == sound.env_var {
        return Err(DecidesError::SoundnessLawInvalid {
            name: name.to_owned(),
            detail: "soundness law `formula` and `env` binders must be distinct".to_owned(),
        });
    }
    if !law.binders().contains(&sound.formula_var) || !law.binders().contains(&sound.env_var) {
        return Err(DecidesError::SoundnessLawInvalid {
            name: name.to_owned(),
            detail: "soundness law must universally quantify both `formula` and `env` binders"
                .to_owned(),
        });
    }
    let expected_lhs = ProofExpr::call(sound.decide_sym, vec![ProofExpr::var(sound.formula_var)]);
    let expected_rhs = ProofExpr::call(
        sound.eval_sym,
        vec![
            ProofExpr::var(sound.formula_var),
            ProofExpr::var(sound.env_var),
        ],
    );
    let shape_ok = matches!(
        law.full_prop(),
        ProofExpr::Binary {
            op: BinOp::Implies,
            lhs,
            rhs,
        } if lhs.as_ref() == &expected_lhs && rhs.as_ref() == &expected_rhs
    );
    if !shape_ok {
        return Err(DecidesError::SoundnessLawInvalid {
            name: name.to_owned(),
            detail: "soundness law must have exact shape `decide(f).implies(eval(f, env))`"
                .to_owned(),
        });
    }
    verify_normalizer_kind_binding(spec_name, name, sound, kind, law_ctx, interner)?;
    Ok((law.grade(), law.digest()))
}

fn verify_normalizer_kind_binding(
    spec_name: SymId,
    name: &str,
    sound: &SoundnessLawSpec,
    kind: &DecidesNormalizerKind,
    law_ctx: &LawContext,
    interner: &Interner,
) -> Result<(), DecidesError> {
    match kind {
        DecidesNormalizerKind::KernelReflect(proc) => {
            if law_ctx.reflect_proc(sound.law_id) != Some(*proc) {
                return Err(DecidesError::SoundnessLawInvalid {
                    name: name.to_owned(),
                    detail: format!(
                        "soundness law {:?} is not bound to kernel ReflectProc::{proc:?}",
                        sound.law_id
                    ),
                });
            }
        }
        DecidesNormalizerKind::StagedKernelTerm {
            arena,
            root,
            input_var,
            body_digest,
            ..
        } => {
            if sound.decide_sym != spec_name {
                return Err(DecidesError::SoundnessLawInvalid {
                    name: name.to_owned(),
                    detail:
                        "StagedKernelTerm soundness law `decide` symbol must match normalizer name"
                            .to_owned(),
                });
            }
            if compute_kernel_term_digest(arena, *root, *input_var, interner) != Some(*body_digest)
            {
                return Err(DecidesError::SoundnessLawInvalid {
                    name: name.to_owned(),
                    detail: "StagedKernelTerm body_digest does not match canonical kernel term"
                        .to_owned(),
                });
            }
        }
        DecidesNormalizerKind::MonoidFlatten { .. }
        | DecidesNormalizerKind::CommMonoidSort { .. } => {}
    }
    Ok(())
}

fn compute_decides_digest(
    name: &str,
    theory_digest: Digest,
    sound_digest: Digest,
    kind: &DecidesNormalizerKind,
    interner: &Interner,
) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(DECIDES_PROC_HASH_TAG);
    h.write_str(name);
    h.write_digest(theory_digest);
    h.write_digest(sound_digest);
    match kind {
        DecidesNormalizerKind::KernelReflect(ReflectProc::Tautology) => h.write_tag(1),
        DecidesNormalizerKind::KernelReflect(ReflectProc::NormalizedPolyEq) => h.write_tag(2),
        DecidesNormalizerKind::MonoidFlatten { op, identity, .. } => {
            h.write_tag(3);
            h.write_str(interner.resolve(*op).unwrap_or("_"));
            h.write_str(identity.and_then(|s| interner.resolve(s)).unwrap_or(""));
        }
        DecidesNormalizerKind::CommMonoidSort { op, identity, .. } => {
            h.write_tag(4);
            h.write_str(interner.resolve(*op).unwrap_or("_"));
            h.write_str(identity.and_then(|s| interner.resolve(s)).unwrap_or(""));
        }
        DecidesNormalizerKind::StagedKernelTerm { body_digest, .. } => {
            h.write_tag(5);
            h.write_digest(*body_digest);
        }
    }
    h.finish()
}
