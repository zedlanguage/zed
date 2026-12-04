//! Independent ZIR-bound verification entry point for [`TerminationCert`]
//! (`design/05-02 §4.1–§4.4`), delegating to [`crate::termination_zir_ctx`].

use zed_intern::Interner;
use zed_zir::ZirModule;

use crate::termination::{TerminationCert, TerminationVerifyError, VerifiedTerminationReport};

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
    crate::termination_zir_ctx::verify_termination_cert_against_zir(cert, module, interner)
}
