//! Reusable `O(V + E)` ZIR termination verification context, batch verifier,
//! duplicate-name / unresolved-symbol rejection, and cross-SCC callee checking.

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_zir::{FuncId, RegionId, ZirModule, validate_module};

use crate::termination::{
    ExternalCalleeObligation, TerminationCert, TerminationProofWitness, TerminationSccCert,
    TerminationVerifyError, VerifiedTerminationReport, verify_termination_cert,
};
use crate::termination_zir_bounds::resolve_inductive_bounds;
use crate::termination_zir_edges::verify_call_edges_against_zir;
use crate::termination_zir_euler::is_verified_euler_driver;
use crate::termination_zir_theta_check::verify_proof_thetas;
use crate::termination_zir_walk::{ZirMemberFacts, extract_member_facts};

/// Independently verified summary for a callee function already checked by `zed-verify`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VerifiedCalleeInfo {
    /// True iff the callee was independently proved `AlwaysEnds` (`Grade::Proved`).
    pub is_proved_total: bool,
    /// Independently verified static memory byte bound (`Some(bytes)` iff `@preallocated`).
    pub static_bytes: Option<u64>,
}

/// Cross-SCC table of independently verified callees keyed by `FuncId` and/or name.
#[derive(Clone, Debug, Default)]
pub struct VerifiedCalleeContext {
    by_func: FastHashMap<FuncId, VerifiedCalleeInfo>,
    by_name: FastHashMap<String, VerifiedCalleeInfo>,
}

impl VerifiedCalleeContext {
    /// Creates an empty verified callee table.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Records an independently verified callee keyed by its ZIR [`FuncId`].
    pub fn insert_func(&mut self, fid: FuncId, info: VerifiedCalleeInfo) {
        self.by_func.insert(fid, info);
    }

    /// Records an independently verified callee keyed by its function name.
    pub fn insert_name(&mut self, name: impl Into<String>, info: VerifiedCalleeInfo) {
        self.by_name.insert(name.into(), info);
    }

    fn lookup(&self, fid: FuncId, name: &str) -> Option<VerifiedCalleeInfo> {
        self.by_func
            .get(&fid)
            .copied()
            .or_else(|| self.by_name.get(name).copied())
    }
}

#[derive(Clone, Copy)]
enum NameSlot {
    Unique(FuncId, RegionId),
    Duplicate,
}

/// Pre-validated, pre-indexed ZIR module handle for `O(V + E)` batch
/// verification of multiple SCC [`TerminationCert`]s against one [`ZirModule`].
pub struct ZirTerminationContext<'a> {
    module: &'a ZirModule,
    interner: &'a Interner,
    by_name: FastHashMap<&'a str, NameSlot>,
}

impl<'a> ZirTerminationContext<'a> {
    /// Validates `module` and indexes all module functions ONCE (`O(V + E)`).
    ///
    /// # Errors
    /// Returns [`TerminationVerifyError::ZirBindingMismatch`] when `module` fails
    /// structural ZIR validation.
    pub fn new(
        module: &'a ZirModule,
        interner: &'a Interner,
    ) -> Result<Self, TerminationVerifyError> {
        validate_module(module).map_err(|_| TerminationVerifyError::ZirBindingMismatch {
            detail: "ZIR module failed structural validation",
        })?;
        let mut by_name: FastHashMap<&'a str, NameSlot> =
            FastHashMap::with_capacity_and_hasher(module.funcs.len(), Default::default());
        for (fid, func) in module.funcs.iter_enumerated() {
            if let Some(name) = interner.resolve(func.name) {
                by_name
                    .entry(name)
                    .and_modify(|slot| *slot = NameSlot::Duplicate)
                    .or_insert(NameSlot::Unique(fid, func.body));
            }
        }
        Ok(Self {
            module,
            interner,
            by_name,
        })
    }

    /// Verifies `cert` against this pre-validated ZIR module using name binding
    /// (rejecting duplicate function names fail-closed in both declaration orders).
    ///
    /// # Errors
    /// Returns [`TerminationVerifyError`] on any invalid obligation or ZIR mismatch.
    pub fn verify_cert(
        &self,
        cert: &TerminationCert,
    ) -> Result<VerifiedTerminationReport, TerminationVerifyError> {
        self.verify_cert_internal(cert, None, None, None)
            .map(|(rep, _)| rep)
    }

    /// Verifies `cert` against this ZIR module AND cross-checks every external
    /// callee obligation against `callees` (fail-closed on missing or disagreeing
    /// callee facts).
    ///
    /// # Errors
    /// Returns [`TerminationVerifyError`] on any invalid obligation, ZIR mismatch,
    /// or external callee disagreement.
    pub fn verify_cert_with_callees(
        &self,
        cert: &TerminationCert,
        callees: &VerifiedCalleeContext,
    ) -> Result<VerifiedTerminationReport, TerminationVerifyError> {
        self.verify_cert_internal(cert, None, Some(callees), None)
            .map(|(rep, _)| rep)
    }

    /// Verifies `cert` against this ZIR module with `callees` and returns both the
    /// verification report and the resolved verified member [`FuncId`] set.
    pub(crate) fn verify_cert_with_callees_and_members(
        &self,
        cert: &TerminationCert,
        callees: &VerifiedCalleeContext,
    ) -> Result<(VerifiedTerminationReport, FastHashSet<FuncId>), TerminationVerifyError> {
        self.verify_cert_internal(cert, None, Some(callees), None)
    }

    /// Verifies `cert` bound to explicit ZIR [`FuncId`]s (disambiguating
    /// overloaded functions from `ElaboratedUnit::func_ids`), cross-checking
    /// external callees against `callees` and recognizing compiler-synthesized
    /// Euler-tour drivers outside `known_user_funcs`.
    ///
    /// # Errors
    /// Returns [`TerminationVerifyError`] on any invalid obligation, arity/name
    /// mismatch, ZIR body mismatch, or external callee disagreement.
    pub fn verify_cert_for_funcs(
        &self,
        cert: &TerminationCert,
        member_fids: &[FuncId],
        callees: &VerifiedCalleeContext,
        known_user_funcs: &FastHashSet<FuncId>,
    ) -> Result<VerifiedTerminationReport, TerminationVerifyError> {
        self.verify_cert_internal(
            cert,
            Some(member_fids),
            Some(callees),
            Some(known_user_funcs),
        )
        .map(|(rep, _)| rep)
    }

    fn verify_cert_internal(
        &self,
        cert: &TerminationCert,
        explicit_fids: Option<&[FuncId]>,
        callees: Option<&VerifiedCalleeContext>,
        known_user_funcs: Option<&FastHashSet<FuncId>>,
    ) -> Result<(VerifiedTerminationReport, FastHashSet<FuncId>), TerminationVerifyError> {
        let report = verify_termination_cert(cert)?;
        let (member_bodies, func_to_member) = match explicit_fids {
            Some(fids) => self.resolve_explicit_funcs(&cert.scc, fids)?,
            None => self.resolve_named_funcs(&cert.scc)?,
        };
        let mut facts = Vec::with_capacity(member_bodies.len());
        for &body in &member_bodies {
            facts.push(extract_member_facts(self.module, body, &func_to_member));
        }
        resolve_inductive_bounds(&mut facts);
        let euler_calls = self.verify_member_facts(
            &cert.scc,
            &facts,
            explicit_fids.is_none(),
            callees,
            known_user_funcs,
        )?;
        verify_proof_thetas(&cert.scc, &facts, euler_calls)?;
        verify_call_edges_against_zir(&cert.scc, &facts)?;
        let verified_fids = func_to_member.keys().copied().collect();
        Ok((report, verified_fids))
    }

    fn resolve_named_funcs(
        &self,
        scc: &TerminationSccCert,
    ) -> Result<(Vec<RegionId>, FastHashMap<FuncId, u32>), TerminationVerifyError> {
        let mut member_bodies = Vec::with_capacity(scc.members.len());
        let mut func_to_member = FastHashMap::default();
        for (idx, m) in scc.members.iter().enumerate() {
            let (fid, body) = match self.by_name.get(m.name.as_str()).copied() {
                Some(NameSlot::Unique(fid, body)) => (fid, body),
                Some(NameSlot::Duplicate) => {
                    return Err(TerminationVerifyError::ZirBindingMismatch {
                        detail: "ZIR module contains duplicate function name",
                    });
                }
                None => {
                    return Err(TerminationVerifyError::ZirBindingMismatch {
                        detail: "SCC member function not found in ZIR module",
                    });
                }
            };
            self.check_member_arity(body, m.param_count)?;
            member_bodies.push(body);
            func_to_member.insert(fid, idx as u32);
        }
        Ok((member_bodies, func_to_member))
    }

    fn resolve_explicit_funcs(
        &self,
        scc: &TerminationSccCert,
        member_fids: &[FuncId],
    ) -> Result<(Vec<RegionId>, FastHashMap<FuncId, u32>), TerminationVerifyError> {
        if member_fids.len() != scc.members.len() {
            return Err(TerminationVerifyError::ZirBindingMismatch {
                detail: "explicit FuncId slice length disagrees with SCC member count",
            });
        }
        let mut member_bodies = Vec::with_capacity(scc.members.len());
        let mut func_to_member = FastHashMap::default();
        for (idx, (m, &fid)) in scc.members.iter().zip(member_fids.iter()).enumerate() {
            let Some(func) = self.module.funcs.get(fid) else {
                return Err(TerminationVerifyError::ZirBindingMismatch {
                    detail: "SCC member FuncId not found in ZIR module",
                });
            };
            let Some(resolved_name) = self.interner.resolve(func.name) else {
                return Err(TerminationVerifyError::ZirBindingMismatch {
                    detail: "SCC member ZIR function has unresolved symbol name",
                });
            };
            if resolved_name != m.name.as_str() {
                return Err(TerminationVerifyError::ZirBindingMismatch {
                    detail: "SCC member name disagrees with ZIR FuncDef name",
                });
            }
            self.check_member_arity(func.body, m.param_count)?;
            if func_to_member.insert(fid, idx as u32).is_some() {
                return Err(TerminationVerifyError::ZirBindingMismatch {
                    detail: "duplicate FuncId bound to multiple SCC members",
                });
            }
            member_bodies.push(func.body);
        }
        Ok((member_bodies, func_to_member))
    }

    fn check_member_arity(
        &self,
        body: RegionId,
        expected: u32,
    ) -> Result<(), TerminationVerifyError> {
        let arity = self.module.regions.get(body).map(|r| r.params.len());
        if arity != Some(expected as usize) {
            return Err(TerminationVerifyError::ZirBindingMismatch {
                detail: "SCC member param_count disagrees with ZIR region arity",
            });
        }
        Ok(())
    }

    fn verify_member_facts(
        &self,
        scc: &TerminationSccCert,
        facts: &[ZirMemberFacts],
        reject_ambiguous_ext_names: bool,
        callees: Option<&VerifiedCalleeContext>,
        known_user_funcs: Option<&FastHashSet<FuncId>>,
    ) -> Result<usize, TerminationVerifyError> {
        let mut euler_calls = 0usize;
        let allows_euler = matches!(
            scc.proof,
            TerminationProofWitness::FiniteCombinator { .. }
                | TerminationProofWitness::RecursiveWithLoops { .. }
        );
        for (m, f) in scc.members.iter().zip(facts.iter()) {
            if f.has_indirect_call && !m.has_indirect_call {
                return Err(TerminationVerifyError::ZirBindingMismatch {
                    detail: "ZIR contains indirect call omitted by certificate",
                });
            }
            if scc.claim_preallocated && (f.has_heap_alloc || f.has_bigint_arith_alloc) {
                return Err(TerminationVerifyError::ZirBindingMismatch {
                    detail: "ZIR performs heap or unbounded exact-Int allocation under @preallocated",
                });
            }
            let mut declared_exts: FastHashMap<&str, Vec<&ExternalCalleeObligation>> =
                FastHashMap::default();
            for ext in &m.external_callees {
                declared_exts
                    .entry(ext.name.as_str())
                    .or_default()
                    .push(ext);
            }
            for &ext_fid in &f.ext_callees {
                if !scc.claim_preallocated
                    && allows_euler
                    && let Some(user_fids) = known_user_funcs
                    && is_verified_euler_driver(self.module, ext_fid, self.interner, user_fids)
                {
                    euler_calls += 1;
                    continue;
                }
                let Some(ext_name) = self
                    .module
                    .funcs
                    .get(ext_fid)
                    .and_then(|fn_def| self.interner.resolve(fn_def.name))
                else {
                    return Err(TerminationVerifyError::ZirBindingMismatch {
                        detail: "ZIR external callee has unresolved symbol name",
                    });
                };
                if reject_ambiguous_ext_names
                    && matches!(self.by_name.get(ext_name), Some(NameSlot::Duplicate))
                {
                    return Err(TerminationVerifyError::ZirBindingMismatch {
                        detail: "ZIR external callee name is duplicated in module",
                    });
                }
                let Some(ext_obs) = declared_exts.get(ext_name) else {
                    return Err(TerminationVerifyError::ZirBindingMismatch {
                        detail: "ZIR invokes external callee omitted by certificate",
                    });
                };
                if let Some(ctx) = callees {
                    for ext_ob in ext_obs {
                        verify_external_callee_against_context(ext_fid, ext_name, ext_ob, ctx)?;
                    }
                }
            }
        }
        Ok(euler_calls)
    }
}

fn verify_external_callee_against_context(
    ext_fid: FuncId,
    ext_name: &str,
    ext_ob: &ExternalCalleeObligation,
    ctx: &VerifiedCalleeContext,
) -> Result<(), TerminationVerifyError> {
    let Some(actual) = ctx.lookup(ext_fid, ext_name) else {
        if ext_ob.is_proved_total || ext_ob.static_bytes.is_some() {
            return Err(TerminationVerifyError::ZirBindingMismatch {
                detail: "external callee lacks verified certificate in callee context",
            });
        }
        return Ok(());
    };
    if ext_ob.is_proved_total && !actual.is_proved_total {
        return Err(TerminationVerifyError::ZirBindingMismatch {
            detail: "certificate claims external callee is total, but callee is unproved",
        });
    }
    if let Some(claimed_b) = ext_ob.static_bytes
        && !actual.static_bytes.is_some_and(|ab| claimed_b >= ab)
    {
        return Err(TerminationVerifyError::ZirBindingMismatch {
            detail: "certificate external callee static_bytes disagrees with verified callee",
        });
    }
    Ok(())
}

/// Independently verifies `cert` AND binds every member, call edge, allocation
/// flag, loop/combinator claim, structural subterm claim, and Farkas premise
/// directly against `module`.
///
/// # Errors
/// Returns [`TerminationVerifyError`] on any invalid certificate obligation or
/// any discrepancy between `cert` and `module`.
pub fn verify_termination_cert_against_zir(
    cert: &TerminationCert,
    module: &ZirModule,
    interner: &Interner,
) -> Result<VerifiedTerminationReport, TerminationVerifyError> {
    ZirTerminationContext::new(module, interner)?.verify_cert(cert)
}

/// Batch-verifies `certs` in callee-first order against a single [`ZirModule`],
/// validating and indexing `module` ONCE (`O(V + E + |certs|)`) and threading
/// verified callee facts across SCCs.
///
/// # Errors
/// Returns [`TerminationVerifyError`] on the first invalid certificate, ZIR
/// mismatch, duplicate function name, or cross-SCC callee disagreement.
pub fn verify_termination_certs_against_zir(
    certs: &[TerminationCert],
    module: &ZirModule,
    interner: &Interner,
) -> Result<Vec<VerifiedTerminationReport>, TerminationVerifyError> {
    let ctx = ZirTerminationContext::new(module, interner)?;
    let mut callees = VerifiedCalleeContext::new();
    let mut reports = Vec::with_capacity(certs.len());
    for cert in certs {
        let rep = ctx.verify_cert_with_callees(cert, &callees)?;
        let info = VerifiedCalleeInfo {
            is_proved_total: rep.verified_always_ends,
            static_bytes: rep.verified_static_bytes,
        };
        for m in &cert.scc.members {
            callees.insert_name(m.name.as_str(), info);
        }
        reports.push(rep);
    }
    Ok(reports)
}
