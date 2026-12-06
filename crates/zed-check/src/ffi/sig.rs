//! Typed `@foreign` and `@export("c")` signature verification (`#lost`
//! portability, `held(by:, aligned:)`, unhandled export failure atoms,
//! `@cryptosafe` secret-leak refusal, and canonical BLAKE3 signature digests).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, FastHashSet, Hasher};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_types::{TypeArena, TypeNode, atom_tags, without_atoms};

use super::FFI_SIG_HASH_DOMAIN;
use super::model::{FfiDirection, FfiExportMode, FfiOwnershipFacet, FfiSigSpec, FfiViolation};
use super::represent::{CReprKind, CReprSummary, check_type_c_representable};

/// Verified FFI signature summary emitted by [`verify_ffi_signature`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedFfiSig {
    /// Declaration name.
    pub name: SymId,
    /// Per-parameter C ABI representation summaries.
    pub param_reprs: Vec<CReprSummary>,
    /// Return-value C ABI representation summary (after stripping `#lost` on `@foreign`).
    pub ret_repr: CReprSummary,
    /// Deterministic BLAKE3 signature digest.
    pub sig_digest: Digest,
}

struct SigMeta {
    fn_name: String,
    lost_sym: SymId,
    export_mode: FfiExportMode,
    is_foreign: bool,
    isolated: bool,
}

/// Verifies a full `@foreign` or `@export("c")` signature specification
/// against C-ABI representability, `#lost` portability, `held(by:, aligned:)`,
/// unhandled failure atoms on `@export("c")`, and `@cryptosafe` secret-leak rules.
pub fn verify_ffi_signature(
    sig: &FfiSigSpec,
    arena: &mut TypeArena,
    interner: &mut Interner,
) -> Result<VerifiedFfiSig, Vec<FfiViolation>> {
    let fn_name = interner.resolve(sig.name).unwrap_or("fn").to_owned();
    let lost_sym = interner.intern("lost");
    let mut violations = Vec::new();
    let (export_mode, is_foreign, commutes_all, isolated) =
        check_direction(sig, &fn_name, &mut violations);

    if is_foreign && sig.in_cryptosafe_scope && !commutes_all {
        violations.push(FfiViolation::SecretLeak {
            span: sig.span,
            detail: format!(
                "non-pure `@foreign` call `{fn_name}` is forbidden inside a `@cryptosafe` constant-time scope"
            ),
            repair_snippet: None,
        });
    }

    let meta = SigMeta {
        fn_name,
        lost_sym,
        export_mode,
        is_foreign,
        isolated,
    };
    let param_reprs = verify_sig_params(sig, &meta, arena, interner, &mut violations);
    let ret_repr = verify_sig_return(sig, &meta, arena, &mut violations);

    if !violations.is_empty() {
        return Err(violations);
    }
    let ret_summary = ret_repr.unwrap_or(CReprSummary {
        kind: CReprKind::Void,
        size: 0,
        align: 1,
    });
    let sig_digest = compute_sig_digest(sig, &param_reprs, ret_summary, interner);
    Ok(VerifiedFfiSig {
        name: sig.name,
        param_reprs,
        ret_repr: ret_summary,
        sig_digest,
    })
}

fn check_direction(
    sig: &FfiSigSpec,
    fn_name: &str,
    violations: &mut Vec<FfiViolation>,
) -> (FfiExportMode, bool, bool, bool) {
    match &sig.direction {
        FfiDirection::ForeignImport {
            library,
            symbol,
            commutes_all,
            isolated,
        } => {
            if library.is_empty() || symbol.is_empty() {
                violations.push(FfiViolation::InvalidAttr {
                    span: sig.span,
                    detail: format!(
                        "`@foreign` on `{fn_name}` requires non-empty library and symbol names"
                    ),
                });
            }
            (FfiExportMode::RawCAbi, true, *commutes_all, *isolated)
        }
        FfiDirection::CExport { export_name, mode } => {
            if export_name.is_empty() {
                violations.push(FfiViolation::InvalidAttr {
                    span: sig.span,
                    detail: format!(
                        "`@export(\"c\")` on `{fn_name}` requires a non-empty C symbol name"
                    ),
                });
            }
            (*mode, false, false, false)
        }
    }
}

fn verify_sig_params(
    sig: &FfiSigSpec,
    meta: &SigMeta,
    arena: &TypeArena,
    interner: &Interner,
    violations: &mut Vec<FfiViolation>,
) -> Vec<CReprSummary> {
    let param_names: FastHashSet<SymId> = sig.params.iter().map(|p| p.name).collect();
    let mut param_reprs = Vec::with_capacity(sig.params.len());
    for param in &sig.params {
        let pname = interner.resolve(param.name).unwrap_or("arg");
        if meta.is_foreign && param.is_secret && !param.declassified {
            violations.push(FfiViolation::SecretLeak {
                span: param.span,
                detail: format!(
                    "`#secret` parameter `{pname}` cannot cross `@foreign` call `{}` without explicit `@declassify`",
                    meta.fn_name
                ),
                repair_snippet: Some(format!("@declassify({pname})")),
            });
        }
        let p_ctx = format!("parameter `{pname}` of `{}`", meta.fn_name);
        let repr = if param.is_handle {
            Ok(CReprSummary {
                kind: CReprKind::ClosedStruct,
                size: sig.target.ptr_size(),
                align: sig.target.ptr_align(),
            })
        } else {
            check_type_c_representable(
                arena,
                param.ty,
                sig.target,
                meta.export_mode,
                false,
                &p_ctx,
                param.span,
            )
        };
        match repr {
            Ok(r) => {
                check_param_ownership(
                    &param.ownership,
                    r.align,
                    &param_names,
                    &p_ctx,
                    param.span,
                    interner,
                    violations,
                );
                param_reprs.push(r);
            }
            Err(v) => violations.push(v),
        }
    }
    param_reprs
}

fn check_param_ownership(
    ownership: &FfiOwnershipFacet,
    param_align: u64,
    param_names: &FastHashSet<SymId>,
    ctx: &str,
    span: Span,
    interner: &Interner,
    violations: &mut Vec<FfiViolation>,
) {
    if let FfiOwnershipFacet::HeldBy { holder, aligned } = ownership {
        if *aligned == 0 || !aligned.is_power_of_two() || u64::from(*aligned) < param_align {
            violations.push(FfiViolation::AlignmentMismatch {
                span,
                detail: format!(
                    "`with held(aligned: {aligned})` on {ctx} must be a power of two >= `{param_align}`"
                ),
            });
        }
        if !param_names.contains(holder) {
            let hname = interner.resolve(*holder).unwrap_or("holder");
            violations.push(FfiViolation::InvalidAttr {
                span,
                detail: format!(
                    "`with held(by: {hname})` on {ctx} references unknown parameter `{hname}`"
                ),
            });
        }
    }
}

fn verify_sig_return(
    sig: &FfiSigSpec,
    meta: &SigMeta,
    arena: &mut TypeArena,
    violations: &mut Vec<FfiViolation>,
) -> Option<CReprSummary> {
    let has_lost = check_return_secret_and_atoms(sig, meta, arena, violations)?;
    if sig.ret.is_handle {
        return Some(CReprSummary {
            kind: CReprKind::ClosedStruct,
            size: sig.target.ptr_size(),
            align: sig.target.ptr_align(),
        });
    }
    let check_ty = if meta.is_foreign && has_lost {
        let stripped = strip_single_atom(arena, sig.ret.ty, meta.lost_sym);
        if stripped == arena.never {
            return Some(CReprSummary {
                kind: CReprKind::CEnum,
                size: 4,
                align: 4,
            });
        }
        stripped
    } else {
        sig.ret.ty
    };
    if matches!(arena.get(check_ty), Some(TypeNode::Unit)) {
        return Some(CReprSummary {
            kind: CReprKind::Void,
            size: 0,
            align: 1,
        });
    }
    let r_ctx = format!("return type of `{}`", meta.fn_name);
    match check_type_c_representable(
        arena,
        check_ty,
        sig.target,
        meta.export_mode,
        true,
        &r_ctx,
        sig.ret.span,
    ) {
        Ok(s) => Some(s),
        Err(v) => {
            violations.push(v);
            None
        }
    }
}

fn check_return_secret_and_atoms(
    sig: &FfiSigSpec,
    meta: &SigMeta,
    arena: &mut TypeArena,
    violations: &mut Vec<FfiViolation>,
) -> Option<bool> {
    if !meta.is_foreign && sig.ret.is_secret && !sig.ret.declassified {
        violations.push(FfiViolation::SecretLeak {
            span: sig.ret.span,
            detail: format!(
                "`@export(\"c\")` function `{}` cannot return `#secret` data without explicit `@declassify`",
                meta.fn_name
            ),
            repair_snippet: Some("@declassify(result)".to_owned()),
        });
    }
    let ret_atoms = atom_tags(arena, sig.ret.ty);
    let has_lost = ret_atoms.contains(&meta.lost_sym);
    let needs_lost = meta.is_foreign
        && (meta.isolated
            || sig.ret.is_handle
            || sig.params.iter().any(|p| p.is_handle || p.is_callback));
    if needs_lost && !has_lost {
        let reason = if meta.isolated {
            "library is declared `isolate: true`"
        } else {
            "signature receives or returns a foreign handle or callback"
        };
        violations.push(FfiViolation::MissingLostAtom {
            span: sig.ret.span,
            fn_name: meta.fn_name.clone(),
            reason: reason.to_owned(),
        });
    }
    if !meta.is_foreign && !ret_atoms.is_empty() && meta.export_mode == FfiExportMode::RawCAbi {
        let non_atom = without_atoms(arena, sig.ret.ty);
        if non_atom != arena.never {
            violations.push(FfiViolation::UnrepresentableType {
                span: sig.ret.span,
                context: format!("return type of `@export(\"c\")` `{}`", meta.fn_name),
                reason: "unhandled failure atom(s) in raw C ABI return union; handle with `else` or export via `--c-library`".to_owned(),
                repair_snippet: None,
                repair_label: None,
            });
            return None;
        }
    }
    Some(has_lost)
}

fn strip_single_atom(
    arena: &mut TypeArena,
    tid: zed_types::TypeId,
    target_atom: SymId,
) -> zed_types::TypeId {
    match arena.get(tid).cloned() {
        Some(TypeNode::Atom(s)) if s == target_atom => arena.never,
        Some(TypeNode::Union(members)) => {
            let kept: Vec<zed_types::TypeId> = members
                .into_iter()
                .filter(|&m| !matches!(arena.get(m), Some(TypeNode::Atom(s)) if *s == target_atom))
                .collect();
            match kept.as_slice() {
                [] => arena.never,
                [only] => *only,
                _ => arena.union(kept),
            }
        }
        _ => tid,
    }
}

fn compute_sig_digest(
    sig: &FfiSigSpec,
    param_reprs: &[CReprSummary],
    ret_repr: CReprSummary,
    interner: &Interner,
) -> Digest {
    let mut h = Hasher::new(Domain::Type);
    h.write_str(FFI_SIG_HASH_DOMAIN);
    h.write_u8(sig.target.tag());
    h.write_str(interner.resolve(sig.name).unwrap_or("_"));
    match &sig.direction {
        FfiDirection::ForeignImport {
            library,
            symbol,
            commutes_all,
            isolated,
        } => {
            h.write_tag(1);
            h.write_str(library);
            h.write_str(symbol);
            h.write_bool(*commutes_all);
            h.write_bool(*isolated);
        }
        FfiDirection::CExport { export_name, mode } => {
            h.write_tag(2);
            h.write_str(export_name);
            h.write_u8(mode.tag());
        }
    }
    ret_repr.kind.hash_into(&mut h);
    h.write_u64(ret_repr.size);
    h.write_u64(ret_repr.align);
    h.write_bool(sig.ret.is_handle);
    hash_ownership_facet(&mut h, &sig.ret.ownership, interner);
    h.write_u64(param_reprs.len() as u64);
    for (p, r) in sig.params.iter().zip(param_reprs.iter()) {
        h.write_str(interner.resolve(p.name).unwrap_or("_"));
        r.kind.hash_into(&mut h);
        h.write_u64(r.size);
        h.write_u64(r.align);
        h.write_bool(p.is_handle);
        h.write_bool(p.is_callback);
        hash_ownership_facet(&mut h, &p.ownership, interner);
    }
    h.finish()
}

fn hash_ownership_facet(h: &mut Hasher, facet: &FfiOwnershipFacet, interner: &Interner) {
    match facet {
        FfiOwnershipFacet::None => h.write_tag(1),
        FfiOwnershipFacet::Release(s) => {
            h.write_tag(2);
            h.write_str(interner.resolve(*s).unwrap_or("_"));
        }
        FfiOwnershipFacet::Keeps(xs) => {
            h.write_tag(3);
            h.write_u64(xs.len() as u64);
            for &s in xs {
                h.write_str(interner.resolve(s).unwrap_or("_"));
            }
        }
        FfiOwnershipFacet::Consumes => h.write_tag(4),
        FfiOwnershipFacet::ConsumesUnless(s) => {
            h.write_tag(5);
            h.write_str(interner.resolve(*s).unwrap_or("_"));
        }
        FfiOwnershipFacet::Borrowed => h.write_tag(6),
        FfiOwnershipFacet::Transfer(s) => {
            h.write_tag(7);
            h.write_str(interner.resolve(*s).unwrap_or("_"));
        }
        FfiOwnershipFacet::HeldBy { holder, aligned } => {
            h.write_tag(8);
            h.write_str(interner.resolve(*holder).unwrap_or("_"));
            h.write_u32(*aligned);
        }
        FfiOwnershipFacet::HandedBack => h.write_tag(9),
        FfiOwnershipFacet::DropsHeld => h.write_tag(10),
    }
}
