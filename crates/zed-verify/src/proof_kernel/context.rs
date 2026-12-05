//! Sealed [`Theorem`], [`LawContext`], [`RegisteredLaw`], and [`ProofKernel`]
//! entry point enforcing the LCF non-forgery discipline.

use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::SymId;

use crate::Grade;
use crate::proof_kernel::check::verify_proof;
use crate::proof_kernel::error::ProofError;
use crate::proof_kernel::expr::{BinOp, ProofExpr};
use crate::proof_kernel::hash::expr_digest;
use crate::proof_kernel::term::{LawId, ProofTerm, ReflectProc};

/// Framed `Domain::Cert` BLAKE3 tag for sealed [`Theorem`] digests.
pub const THEOREM_HASH_TAG: &str = "zed.verify.proof_kernel.theorem.v1";

/// Sealed LCF theorem produced solely by [`ProofKernel::verify`].
///
/// All fields are private with zero public constructors or unchecked conversions,
/// enforcing the LCF guarantee that no external code can fabricate a `Theorem`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Theorem {
    prop: ProofExpr,
    grade: Grade,
    digest: Digest,
    law_deps: Vec<LawId>,
}

impl Theorem {
    pub(crate) const fn seal(
        prop: ProofExpr,
        grade: Grade,
        digest: Digest,
        law_deps: Vec<LawId>,
    ) -> Self {
        Self {
            prop,
            grade,
            digest,
            law_deps,
        }
    }

    /// Returns the verified proposition in `O(1)` time with zero allocations.
    #[must_use]
    pub const fn prop(&self) -> &ProofExpr {
        &self.prop
    }

    /// Returns the achieved [`Grade`] in `O(1)` time with zero allocations.
    #[must_use]
    pub const fn grade(&self) -> Grade {
        self.grade
    }

    /// Returns the canonical `Domain::Cert` BLAKE3 digest in `O(1)` time with
    /// zero allocations.
    #[must_use]
    pub const fn digest(&self) -> Digest {
        self.digest
    }

    /// Returns the sorted, deduplicated law identifiers cited during verification.
    #[must_use]
    pub fn law_deps(&self) -> &[LawId] {
        &self.law_deps
    }
}

/// Immutable law record managed exclusively inside [`LawContext`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegisteredLaw {
    id: LawId,
    binders: Vec<SymId>,
    full_prop: ProofExpr,
    premises: Vec<ProofExpr>,
    conclusion: ProofExpr,
    grade: Grade,
    digest: Digest,
}

impl RegisteredLaw {
    /// Law identifier.
    #[must_use]
    pub const fn id(&self) -> LawId {
        self.id
    }

    /// Universally quantified binder list in positional order.
    #[must_use]
    pub fn binders(&self) -> &[SymId] {
        &self.binders
    }

    /// Full proposition prior to curried implication peeling.
    #[must_use]
    pub const fn full_prop(&self) -> &ProofExpr {
        &self.full_prop
    }

    /// Peeled implication premises required when instantiating the conclusion.
    #[must_use]
    pub fn premises(&self) -> &[ProofExpr] {
        &self.premises
    }

    /// Peeled conclusion proposition.
    #[must_use]
    pub const fn conclusion(&self) -> &ProofExpr {
        &self.conclusion
    }

    /// Achieved grade of this law.
    #[must_use]
    pub const fn grade(&self) -> Grade {
        self.grade
    }

    /// Canonical digest of this law.
    #[must_use]
    pub const fn digest(&self) -> Digest {
        self.digest
    }
}

/// Sealed law registry preventing unverified `Grade::Proved` forgery.
#[derive(Clone, Debug, Default)]
pub struct LawContext {
    laws: Vec<RegisteredLaw>,
    reflect_procs: FastHashMap<LawId, ReflectProc>,
}

impl LawContext {
    /// Creates an empty law context containing zero hidden axioms.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Registers an explicit TCB axiom (`Grade::Axiom`).
    ///
    /// # Errors
    /// Returns [`ProofError::DuplicateBinder`] if `binders` repeats a symbol.
    pub fn register_axiom(
        &mut self,
        binders: Vec<SymId>,
        prop: ProofExpr,
    ) -> Result<LawId, ProofError> {
        let digest = compute_law_digest(Grade::Axiom, &binders, &prop);
        self.push_law(binders, prop, Grade::Axiom, digest)
    }

    /// Registers a bounded/checked non-proof-grade law (`Grade::Checked`).
    ///
    /// Because `Grade::Checked < Grade::Proved`, this can never forge a
    /// proof-grade theorem or satisfy [`ProofTerm::Reflect`].
    ///
    /// # Errors
    /// Returns [`ProofError::DuplicateBinder`] if `binders` repeats a symbol.
    pub fn register_checked_law(
        &mut self,
        binders: Vec<SymId>,
        prop: ProofExpr,
    ) -> Result<LawId, ProofError> {
        let digest = compute_law_digest(Grade::Checked, &binders, &prop);
        self.push_law(binders, prop, Grade::Checked, digest)
    }

    /// Registers a previously sealed [`Theorem`] as a reusable law inheriting
    /// `theorem.grade()` and `theorem.digest()`.
    ///
    /// # Errors
    /// Returns [`ProofError::DuplicateBinder`] if `binders` repeats a symbol.
    pub fn register_theorem(
        &mut self,
        binders: Vec<SymId>,
        theorem: &Theorem,
    ) -> Result<LawId, ProofError> {
        self.push_law(
            binders,
            theorem.prop().clone(),
            theorem.grade(),
            theorem.digest(),
        )
    }

    /// Associates an existing soundness law with a pure kernel [`ReflectProc`].
    ///
    /// Note: [`ProofKernel::verify`] still enforces `law.grade() >= Grade::Proved`
    /// whenever [`ProofTerm::Reflect`] cites `sound`.
    ///
    /// # Errors
    /// Returns [`ProofError::UnknownLaw`] if `sound` is not registered.
    pub fn bind_reflect_proc(&mut self, sound: LawId, proc: ReflectProc) -> Result<(), ProofError> {
        if self.get(sound).is_none() {
            return Err(ProofError::UnknownLaw { law: sound });
        }
        self.reflect_procs.insert(sound, proc);
        Ok(())
    }

    /// Looks up a registered law by [`LawId`] in `O(1)` time.
    #[must_use]
    pub fn get(&self, id: LawId) -> Option<&RegisteredLaw> {
        self.laws.get(id.0 as usize)
    }

    /// Looks up the [`ReflectProc`] bound to `id`, if any.
    #[must_use]
    pub fn reflect_proc(&self, id: LawId) -> Option<ReflectProc> {
        self.reflect_procs.get(&id).copied()
    }

    fn push_law(
        &mut self,
        binders: Vec<SymId>,
        full_prop: ProofExpr,
        grade: Grade,
        digest: Digest,
    ) -> Result<LawId, ProofError> {
        let mut seen = FastHashSet::with_capacity_and_hasher(binders.len(), Default::default());
        for &b in &binders {
            if !seen.insert(b) {
                return Err(ProofError::DuplicateBinder { var: b });
            }
        }
        let (premises, conclusion) = peel_implications(&full_prop);
        let id = LawId(self.laws.len() as u32);
        self.laws.push(RegisteredLaw {
            id,
            binders,
            full_prop,
            premises,
            conclusion,
            grade,
            digest,
        });
        Ok(id)
    }
}

fn peel_implications(prop: &ProofExpr) -> (Vec<ProofExpr>, ProofExpr) {
    let mut premises = Vec::new();
    let mut cur = prop;
    while let ProofExpr::Binary {
        op: BinOp::Implies,
        lhs,
        rhs,
    } = cur
    {
        premises.push((**lhs).clone());
        cur = rhs;
    }
    (premises, cur.clone())
}

fn compute_law_digest(grade: Grade, binders: &[SymId], prop: &ProofExpr) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("zed.verify.proof_kernel.law.v1");
    h.write_tag(grade_tag(grade));
    h.write_u64(binders.len() as u64);
    for &b in binders {
        h.write_u64(u64::from(b.raw()));
    }
    h.write_digest(expr_digest(prop));
    h.finish()
}

pub(crate) const fn grade_tag(grade: Grade) -> u8 {
    match grade {
        Grade::Assumed => 0,
        Grade::Checked => 1,
        Grade::Proved => 2,
        Grade::Axiom => 3,
    }
}

/// Stateless tiny-TCB LCF proof checker producing sealed [`Theorem`] values.
#[derive(Clone, Copy, Debug, Default)]
pub struct ProofKernel;

impl ProofKernel {
    /// Independently checks `proof` against `goal` under `ctx` using strictly
    /// iterative worklist evaluation, returning a sealed [`Theorem`] on success.
    ///
    /// # Errors
    /// Returns a [`ProofError`] describing the first failed check.
    pub fn verify(
        ctx: &LawContext,
        goal: &ProofExpr,
        proof: &ProofTerm,
    ) -> Result<Theorem, ProofError> {
        verify_proof(ctx, goal, proof)
    }
}
