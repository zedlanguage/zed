//! Canonical, allocation-order-independent interface-pinned BLAKE3 hashing for
//! algebraic theories (`design/04-01 §8.1(2)`, `design/04-06 §4.3(3)`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_types::{TypeArena, format_type};

use super::THEORY_INTERFACE_HASH_TAG;
use super::expr_subst::expr_digest;
use super::model::{TheoryLaw, TheoryOpSpec, TheoryPredicateSpec};
use super::registry::sym_str;

/// Computes the canonical interface-pinned BLAKE3 digest of a theory from its
/// name, type parameters, sorted operations (including canonical parameter and
/// return types), sorted `@erased` predicates, and sorted laws — strictly
/// independent of any provider model's implementation.
#[must_use]
pub(super) fn compute_theory_interface_digest(
    name: SymId,
    type_params: &[SymId],
    ops: &[TheoryOpSpec],
    preds: &[TheoryPredicateSpec],
    laws: &[TheoryLaw],
    arena: &TypeArena,
    interner: &Interner,
) -> Digest {
    let mut h = Hasher::new(Domain::Type);
    h.write_str(THEORY_INTERFACE_HASH_TAG);
    h.write_str(sym_str(interner, name));
    h.write_u64(type_params.len() as u64);
    for &tp in type_params {
        h.write_str(sym_str(interner, tp));
    }
    hash_ops_sorted(&mut h, ops, arena, interner);
    hash_preds_sorted(&mut h, preds, interner);
    hash_laws_sorted(&mut h, laws, interner);
    h.finish()
}

type ArrowHashKey = (Vec<String>, String, bool, Option<Digest>);
type OpHashEntry<'a> = (&'a str, u16, Vec<ArrowHashKey>);

fn hash_ops_sorted(h: &mut Hasher, ops: &[TheoryOpSpec], arena: &TypeArena, interner: &Interner) {
    let mut entries: Vec<OpHashEntry<'_>> = ops
        .iter()
        .map(|op| {
            let arrows = op
                .arrows
                .iter()
                .map(|a| {
                    let params = a
                        .param_types
                        .iter()
                        .map(|&pt| format_type(arena, interner, pt))
                        .collect();
                    let ret = format_type(arena, interner, a.ret_type);
                    (
                        params,
                        ret,
                        a.is_failure_arrow,
                        a.guard.as_ref().map(|g| expr_digest(g, interner)),
                    )
                })
                .collect();
            (sym_str(interner, op.name), op.arity, arrows)
        })
        .collect();
    entries.sort_unstable();
    h.write_u64(entries.len() as u64);
    for (op_name, arity, arrows) in entries {
        h.write_str(op_name);
        h.write_u64(u64::from(arity));
        h.write_u64(arrows.len() as u64);
        for (params, ret, is_fail, guard_dig) in arrows {
            h.write_u64(params.len() as u64);
            for pt in params {
                h.write_str(&pt);
            }
            h.write_str(&ret);
            h.write_tag(u8::from(is_fail));
            match guard_dig {
                Some(d) => {
                    h.write_tag(1);
                    h.write_digest(d);
                }
                None => h.write_tag(0),
            }
        }
    }
}

fn hash_preds_sorted(h: &mut Hasher, preds: &[TheoryPredicateSpec], interner: &Interner) {
    let mut entries: Vec<(&str, u16, Digest)> = preds
        .iter()
        .map(|p| (sym_str(interner, p.name), p.arity, p.signature_digest))
        .collect();
    entries.sort_unstable();
    h.write_u64(entries.len() as u64);
    for (pname, arity, sig) in entries {
        h.write_str(pname);
        h.write_u64(u64::from(arity));
        h.write_digest(sig);
    }
}

fn hash_laws_sorted(h: &mut Hasher, laws: &[TheoryLaw], interner: &Interner) {
    let mut entries: Vec<(&str, Digest)> = laws
        .iter()
        .map(|l| (sym_str(interner, l.name), l.canonical_digest(interner)))
        .collect();
    entries.sort_unstable();
    h.write_u64(entries.len() as u64);
    for (lname, dig) in entries {
        h.write_str(lname);
        h.write_digest(dig);
    }
}
