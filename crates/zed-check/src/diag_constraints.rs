//! Canonical surface-syntax `active_constraints` extraction from live
//! [`TypeEnv`] narrowing and scalar-domain premises (`design/04-07 §7`).
//!
//! Invoked strictly on diagnostic emission paths (zero happy-path checking cost),
//! scanning bounded `TrialTx`-tracked stacks (`narrowed_stack` and
//! `refined_local_stack`) in strict `O(1)` time per diagnostic regardless of
//! module size or local binding count.

use zed_diag::DiagDoc;
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_types::{Carrier, TypeArena, TypeId, TypeNode, format_type};

use crate::env::TypeEnv;

/// Maximum number of active domain/narrowing premises attached to one diagnostic
/// so agent JSON payloads remain concise and `O(1)` per error.
pub const MAX_ACTIVE_CONSTRAINTS: usize = 8;

/// Hard per-stack scan window guaranteeing strict `O(1)` work per diagnostic
/// even inside a single function with thousands of refined local bindings.
const MAX_CONSTRAINT_SCAN: usize = 32;

/// Returns `true` when `ty` carries a non-trivial numeric/domain refinement
/// (bounded interval, singleton, congruence, set difference, float range/non-NaN,
/// or uninhabited `never`) rather than an unrefined top carrier.
#[must_use]
pub fn is_refined_domain_type(arena: &TypeArena, ty: TypeId) -> bool {
    if ty == arena.never || matches!(arena.get(ty), Some(TypeNode::Diff(..))) {
        return true;
    }
    let mask = arena.carriers(ty);
    let unrefined = [
        (Carrier::Int.mask(), arena.int_ty),
        (Carrier::F64.mask(), arena.f64_ty),
        (Carrier::F32.mask(), arena.f32_ty),
        (Carrier::F16.mask(), arena.f16_ty),
        (Carrier::Bf16.mask(), arena.bf16_ty),
    ];
    unrefined.iter().any(|&(m, top)| mask == m && ty != top)
}

/// Collects active branch-narrowed types and function-local refined scalar-domain
/// premises from `env` in strict `O(1)` time, sorted deterministically with live
/// branch narrowings listed before declared domain refinements.
#[must_use]
pub fn collect_active_constraints(env: &TypeEnv, interner: &Interner) -> Vec<String> {
    if env.narrowed_stack.is_empty() && env.refined_local_stack.is_empty() {
        return Vec::new();
    }
    let mut entries: Vec<(bool, &str, DefId, TypeId)> = Vec::new();

    for &def in env.narrowed_stack.iter().rev().take(MAX_CONSTRAINT_SCAN) {
        let base_ty = env.def_types.get(def).copied();
        let narrowed_ty = env.narrowed.get(def).copied();
        if let (Some(&sym), Some(nty)) = (env.def_names.get(def), narrowed_ty)
            && Some(nty) != base_ty
            && env.scope_syms.get(&sym) == Some(&def)
            && let Some(name) = interner.resolve(sym)
        {
            entries.push((false, name, def, nty));
        }
    }

    for &(sym, def) in env
        .refined_local_stack
        .iter()
        .rev()
        .take(MAX_CONSTRAINT_SCAN)
    {
        if env.scope_syms.get(&sym) == Some(&def)
            && !entries.iter().any(|e| e.2 == def)
            && let (Some(name), Some(eff_ty)) = (interner.resolve(sym), env.effective_type(def))
        {
            entries.push((true, name, def, eff_ty));
        }
    }

    entries.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(b.1)));
    entries.truncate(MAX_ACTIVE_CONSTRAINTS);
    entries
        .into_iter()
        .map(|(_, name, _, ty)| format!("{name}: {}", format_type(&env.arena, interner, ty)))
        .collect()
}

/// Attaches live `env` constraints (deduplicated against any constraints already
/// attached, such as remap key-parameter domains) and pushes `diag` into `env`.
pub(crate) fn push_constrained_diag(env: &mut TypeEnv, interner: &Interner, mut diag: DiagDoc) {
    let live = collect_active_constraints(env, interner);
    for premise in live {
        if diag.active_constraints.len() >= MAX_ACTIVE_CONSTRAINTS {
            break;
        }
        if !diag.active_constraints.contains(&premise) {
            diag.active_constraints.push(premise);
        }
    }
    env.push_diag(diag);
}
