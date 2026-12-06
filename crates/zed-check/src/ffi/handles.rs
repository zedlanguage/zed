//! Linear `mustConsume` foreign handle contract verification (`design/05-06 §§3, 4.1`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_span::Span;

use crate::ports_consume::MustConsumeDecl;

pub use super::handle_flow::{HandleFlowOp, verify_handle_flow};
use super::model::FfiViolation;

/// Metadata describing a single C finalizer function for a foreign handle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FfiFinalizerSpec {
    /// Finalizer function symbol (e.g. `fclose`, `commit`, `ringExit`).
    pub name: SymId,
    /// `true` iff the handle parameter carries `with consumes()` or `with consumes(unless:)`.
    pub handle_param_consumes: bool,
    /// Optional error atom under which ownership is retained (`with consumes(unless: #err)`).
    pub consumes_unless: Option<SymId>,
    /// Failure atoms that this C finalizer may return (non-empty => fallible finalizer!).
    pub failure_atoms: Vec<SymId>,
    /// `true` iff the finalizer return union includes `#lost`.
    pub has_lost_atom: bool,
    /// Source span of the finalizer declaration.
    pub span: Span,
}

/// Static contract for a foreign resource handle (`Ptr(Handle)` or `Fd`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FfiHandleContract {
    /// Resource handle type name.
    pub handle_name: SymId,
    /// Optional linear `with mustConsume(by:, else:)` declaration.
    pub must_consume: Option<MustConsumeDecl>,
    /// Optional silent automatic `with release(fn)` destructor.
    pub release_fn: Option<SymId>,
    /// All finalizer declarations associated with this handle.
    pub finalizers: Vec<FfiFinalizerSpec>,
    /// Declaration span of the handle type.
    pub decl_span: Span,
}

/// Validates a foreign handle's `mustConsume` / `release` / fallible C finalizer
/// contract (`design/05-06 §§3, 4.1`).
#[must_use]
pub fn verify_ffi_handle_contract(
    contract: &FfiHandleContract,
    interner: &Interner,
) -> Vec<FfiViolation> {
    let hname = interner.resolve(contract.handle_name).unwrap_or("Handle");
    let mut violations = Vec::new();
    let has_fallible = contract
        .finalizers
        .iter()
        .any(|f| !f.failure_atoms.is_empty());

    if has_fallible && contract.must_consume.is_none() {
        violations.push(FfiViolation::MustConsumeHandle {
            span: contract.decl_span,
            decl_span: None,
            detail: format!(
                "foreign handle `{hname}` has a fallible C finalizer and must declare `with mustConsume(by:, else:)` instead of silent `release(...)` drop"
            ),
            remediation: Some(
                "attach `with mustConsume(by: [close], else: \"explicitly close handle and check failure atoms\")`"
                    .to_owned(),
            ),
            repair_consumers: contract
                .finalizers
                .iter()
                .map(|f| interner.resolve(f.name).unwrap_or("close").to_owned())
                .collect(),
        });
    }
    if contract.must_consume.is_some() && contract.release_fn.is_some() {
        violations.push(FfiViolation::MustConsumeHandle {
            span: contract.decl_span,
            decl_span: None,
            detail: format!(
                "foreign handle `{hname}` cannot combine linear `mustConsume` with silent `with release(...)`; use `with onAbort(fn)` strictly for abnormal stops"
            ),
            remediation: None,
            repair_consumers: Vec::new(),
        });
    }

    let fin_map = check_finalizer_decls(contract, hname, interner, &mut violations);
    check_must_consume_consumers(contract, hname, &fin_map, interner, &mut violations);
    violations
}

fn check_finalizer_decls<'a>(
    contract: &'a FfiHandleContract,
    hname: &str,
    interner: &Interner,
    violations: &mut Vec<FfiViolation>,
) -> FastHashMap<SymId, &'a FfiFinalizerSpec> {
    let mut fin_map = FastHashMap::default();
    for fin in &contract.finalizers {
        let fname = interner.resolve(fin.name).unwrap_or("finalizer");
        fin_map.insert(fin.name, fin);
        if !fin.handle_param_consumes {
            violations.push(FfiViolation::MustConsumeHandle {
                span: fin.span,
                decl_span: Some(contract.decl_span),
                detail: format!(
                    "C finalizer `{fname}` for handle `{hname}` must mark its handle parameter `with consumes()`"
                ),
                remediation: None,
                repair_consumers: Vec::new(),
            });
        }
        if !fin.has_lost_atom {
            violations.push(FfiViolation::MissingLostAtom {
                span: fin.span,
                fn_name: fname.to_owned(),
                reason: format!("finalizer consumes foreign handle `{hname}`"),
            });
        }
    }
    fin_map
}

fn check_must_consume_consumers(
    contract: &FfiHandleContract,
    hname: &str,
    fin_map: &FastHashMap<SymId, &FfiFinalizerSpec>,
    interner: &Interner,
    violations: &mut Vec<FfiViolation>,
) {
    let Some(mc) = &contract.must_consume else {
        return;
    };
    if mc.consumers.is_empty() {
        violations.push(FfiViolation::MustConsumeHandle {
            span: mc.decl_span,
            decl_span: Some(contract.decl_span),
            detail: format!("`mustConsume` on handle `{hname}` lists zero consumers"),
            remediation: None,
            repair_consumers: Vec::new(),
        });
    }
    for &c_sym in &mc.consumers {
        if !fin_map.contains_key(&c_sym) {
            let cname = interner.resolve(c_sym).unwrap_or("consumer");
            violations.push(FfiViolation::MustConsumeHandle {
                span: mc.decl_span,
                decl_span: Some(contract.decl_span),
                detail: format!(
                    "`mustConsume` consumer `{cname}` for handle `{hname}` has no matching `@foreign` finalizer signature"
                ),
                remediation: None,
                repair_consumers: Vec::new(),
            });
        }
        if mc.on_abort == Some(c_sym) {
            let cname = interner.resolve(c_sym).unwrap_or("abort");
            violations.push(FfiViolation::MustConsumeHandle {
                span: mc.decl_span,
                decl_span: Some(contract.decl_span),
                detail: format!(
                    "`onAbort` handler `{cname}` on `{hname}` is reserved for Step-2 stop unwinding and should not duplicate a normal `mustConsume` consumer"
                ),
                remediation: None,
                repair_consumers: Vec::new(),
            });
        }
    }
}
