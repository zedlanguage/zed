//! Monomorphic introspective generic checker enforcing all three normative
//! rules from `design/04-06 §8.3`:
//! 1. Explicit signature required.
//! 2. Per-instance error reporting at the instantiating call site naming `T` and
//!    the failing arm.
//! 3. Finite subterm instantiation: recursive calls allowed ONLY at `T` or a
//!    type strictly reachable in the regular unfolding of `T` (rejecting growing
//!    types such as `(T, T)`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_span::Span;
use zed_types::{TypeArena, TypeId, TypeNode, format_type, unfold_head};

use super::{
    E_INTROSPECT_GENERIC_ARM_ERROR, E_INTROSPECT_GENERIC_SIGNATURE, E_INTROSPECT_NON_SUBTERM_REC,
};

/// Declaration metadata of an introspective generic function (reading `T::shape`
/// or `T::fields`, `design/04-06 §8.3`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntrospectiveGenericDef {
    /// Function name.
    pub name: String,
    /// Whether an explicit signature was written (`§8.3.1`).
    pub has_explicit_signature: bool,
    /// Explicit written signature type when present.
    pub signature_ty: Option<TypeId>,
    /// Declaration span.
    pub span: Span,
}

/// Type-checking result for one `T::shape` match arm under concrete type `T`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArmCheckResult {
    /// Human-readable arm pattern label (e.g. `#struct`, `#union`, `#scalar`).
    pub arm_label: String,
    /// Arm checking outcome (`Ok(arm_ty)` or `Err(reason)`).
    pub result: Result<TypeId, String>,
}

/// Monomorphic instantiation record for checking an introspective generic at `type_arg`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntrospectiveInstantiation {
    /// Concrete type argument `T` at the call site.
    pub type_arg: TypeId,
    /// Instantiating call-site span (where library arm errors are reported).
    pub call_site: Span,
    /// Recursive introspective calls `(recursive_type_arg, call_span)` emitted by this instance.
    pub recursive_calls: Vec<(TypeId, Span)>,
    /// Per-arm type-checking outcomes evaluated after `mix` reads `T::shape` / `T::fields`.
    pub arm_results: Vec<ArmCheckResult>,
}

/// Iteratively collects all types reachable in the regular unfolding of `root_ty`
/// (including `root_ty` itself and every field, union member, atom payload,
/// tuple item, element, key, value, parameter, and result type) (`design/04-06 §8.3.3`).
#[must_use]
pub fn collect_regular_subterms(arena: &mut TypeArena, root_ty: TypeId) -> FastHashSet<TypeId> {
    let mut visited: FastHashSet<TypeId> = FastHashSet::default();
    let mut worklist: Vec<TypeId> = vec![root_ty];
    while let Some(cur) = worklist.pop() {
        if !visited.insert(cur) {
            continue;
        }
        let Some(node) = arena.get(cur).cloned() else {
            continue;
        };
        match node {
            TypeNode::AtomPayload { payload, .. } => worklist.push(payload),
            TypeNode::Tuple(items) | TypeNode::Union(items) | TypeNode::Inter(items) => {
                worklist.extend(items.iter().copied());
            }
            TypeNode::Record(rec) => {
                worklist.extend(rec.fields.iter().map(|f| f.ty));
            }
            TypeNode::Neg(inner)
            | TypeNode::Array { elem: inner, .. }
            | TypeNode::Set(inner)
            | TypeNode::Range { elem: inner, .. } => worklist.push(inner),
            TypeNode::Diff(lhs, rhs)
            | TypeNode::BiMap {
                key: lhs, val: rhs, ..
            } => {
                worklist.push(lhs);
                worklist.push(rhs);
            }
            TypeNode::Morphism {
                guarantee,
                permission,
                val,
                ..
            } => {
                worklist.push(guarantee);
                worklist.push(permission);
                worklist.push(val);
            }
            TypeNode::Fn { params, ret } => {
                worklist.extend(params.iter().copied());
                worklist.push(ret);
            }
            TypeNode::Mu { .. } => {
                if let Ok(unfolded) = unfold_head(arena, cur) {
                    worklist.push(unfolded);
                }
            }
            TypeNode::Never
            | TypeNode::Any
            | TypeNode::Unit
            | TypeNode::Bool
            | TypeNode::BoolLit(_)
            | TypeNode::Int(_)
            | TypeNode::Rat
            | TypeNode::Float(_)
            | TypeNode::Utf8String
            | TypeNode::Bytes
            | TypeNode::AnyAtom
            | TypeNode::Atom(_)
            | TypeNode::MuVar(_) => {}
        }
    }
    visited
}

/// Verifies all three normative rules for monomorphic introspective generics
/// (`design/04-06 §8.3`): explicit signature, per-instance arm errors at the
/// call site, and finite subterm recursive instantiation.
pub fn check_introspective_generic(
    arena: &mut TypeArena,
    interner: &Interner,
    def: &IntrospectiveGenericDef,
    inst: &IntrospectiveInstantiation,
) -> Result<(), Vec<DiagDoc>> {
    let mut diags = Vec::new();
    // Rule 1: Explicit signature required.
    if !def.has_explicit_signature || def.signature_ty.is_none() {
        diags.push(
            DiagDoc::error(
                E_INTROSPECT_GENERIC_SIGNATURE,
                def.span,
                format!(
                    "introspective generic `{}` must declare an explicit type signature",
                    def.name
                ),
            )
            .with_note(
                "callers type-check against the written signature to preserve separate compilation",
            ),
        );
    }

    let t_str = format_type(arena, interner, inst.type_arg);

    // Rule 2: Per-instance arm error reporting at instantiating call site naming `T` and arm.
    for arm in &inst.arm_results {
        if let Err(ref reason) = arm.result {
            diags.push(
                DiagDoc::error(
                    E_INTROSPECT_GENERIC_ARM_ERROR,
                    inst.call_site,
                    format!(
                        "introspective generic `{}` failed for instantiation `{t_str}` in arm `{}`: {reason}",
                        def.name, arm.arm_label
                    ),
                )
                .with_note(format!(
                    "reported at call site for type `{t_str}` (failing arm: `{}`)",
                    arm.arm_label
                )),
            );
        }
    }

    // Rule 3: Finite subterm instantiation (`rec_ty` must lie in regular unfolding of `T`).
    let allowed_subterms = collect_regular_subterms(arena, inst.type_arg);
    for &(rec_ty, rec_span) in &inst.recursive_calls {
        if !allowed_subterms.contains(&rec_ty) {
            let rec_str = format_type(arena, interner, rec_ty);
            diags.push(
                DiagDoc::error(
                    E_INTROSPECT_NON_SUBTERM_REC,
                    rec_span,
                    format!(
                        "introspective generic `{}` instantiated recursively at non-subterm `{rec_str}` while checking `{t_str}`",
                        def.name
                    ),
                )
                .with_note(
                    "recursive introspective calls may only instantiate at `T` or a type strictly reachable in the regular unfolding of `T`",
                ),
            );
        }
    }

    if diags.is_empty() { Ok(()) } else { Err(diags) }
}
