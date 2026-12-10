//! Iterative translation of semantic [`zed_types::TypeId`]s and `zed-domains`
//! bounds into explicit [`zed_zir::EdgeFact`] annotations, plus exact literal
//! decoders shared across ZIR and kernel lowering.

use zed_domains::{Bound, IntDomain, Interval};
use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;
use zed_types::{FloatKind, TypeArena, TypeId, TypeNode};
use zed_zir::{
    Congruence as ZirCongruence, ConstVal, DomainSummary, EdgeFact, IntInterval, ValueId, ZirType,
};

use crate::elab::ElabError;
use crate::elab::lower_expr_step::ZirLowerer;
use crate::lit::{parse_float_lexeme, parse_int_lexeme};
pub use crate::lit::{parse_rat_lit, unescape_string_lit};

/// Translates a semantic [`TypeId`] into an explicit [`EdgeFact`] carrying both
/// exact runtime representation (`ZirType`) and `zed-domains` refinement bounds
/// (`DomainSummary`), iteratively without native recursion.
#[must_use]
pub fn lower_type_to_edge_fact(arena: &TypeArena, root: TypeId) -> EdgeFact {
    crate::elab::block_elab::ty_cache::lower_type_to_edge_fact_dag(arena, root)
}

pub(crate) fn dedup_zir_union(raw: Vec<ZirType>) -> Vec<ZirType> {
    let mut dedup = Vec::with_capacity(raw.len());
    let mut seen_unit = FastHashSet::default();
    let mut seen_atoms: FastHashSet<Option<SymId>> = FastHashSet::default();
    let mut compound_idxs: Vec<usize> = Vec::new();
    for item in raw {
        let is_new = match item {
            ZirType::Unit
            | ZirType::Bool
            | ZirType::Int
            | ZirType::Rat
            | ZirType::F32
            | ZirType::F64
            | ZirType::Str
            | ZirType::Bytes
            | ZirType::Unknown => seen_unit.insert(std::mem::discriminant(&item)),
            ZirType::Atom(sym) => seen_atoms.insert(sym),
            _ => {
                let dup = compound_idxs.iter().any(|&idx| dedup[idx] == item);
                if !dup {
                    compound_idxs.push(dedup.len());
                }
                !dup
            }
        };
        if is_new {
            dedup.push(item);
        }
    }
    dedup
}

pub(crate) fn pick_inter_representative(arena: &TypeArena, arms: &[TypeId]) -> TypeId {
    for &arm in arms {
        if matches!(arena.get(arm), Some(TypeNode::Int(_))) {
            return arm;
        }
    }
    for &arm in arms {
        if !matches!(arena.get(arm), Some(TypeNode::Any | TypeNode::Neg(_))) {
            return arm;
        }
    }
    arms.first().copied().unwrap_or(arena.any)
}

pub(crate) fn int_domain_to_summary(dom: &IntDomain) -> Option<DomainSummary> {
    let interval = match dom.interval() {
        Interval::Empty => return Some(DomainSummary::bottom()),
        Interval::Range { lo, hi } => {
            let lo_opt = match lo {
                Bound::Finite(v) => Some(v.clone()),
                Bound::NegInf | Bound::PosInf => None,
            };
            let hi_opt = match hi {
                Bound::Finite(v) => Some(v.clone()),
                Bound::NegInf | Bound::PosInf => None,
            };
            if lo_opt.is_none() && hi_opt.is_none() {
                None
            } else {
                Some(IntInterval {
                    lo: lo_opt,
                    hi: hi_opt,
                })
            }
        }
    };

    let cong_raw = dom.congruence();
    let congruence = if cong_raw.modulus == Int::one() {
        None
    } else {
        ZirCongruence::new(cong_raw.residue.clone(), cong_raw.modulus.clone())
    };

    let finite_set = dom.finite_set().map(|fs| fs.iter().cloned().collect());

    if interval.is_none() && congruence.is_none() && finite_set.is_none() {
        None
    } else {
        Some(DomainSummary {
            interval,
            congruence,
            finite_set,
            is_bottom: false,
        })
    }
}

/// Read-only iterative field-type projection over `&TypeArena` (zero cloning).
///
/// Returns `Some(ty)` only when every non-atom union branch guarantees `field`
/// and agrees on the same exact `TypeId`; otherwise returns `None`.
pub(crate) fn readonly_record_field_type(
    arena: &TypeArena,
    root: TypeId,
    field: SymId,
) -> Option<TypeId> {
    enum Step {
        Enter(TypeId),
        Finish(usize, bool),
    }
    let mut work = vec![Step::Enter(root)];
    let mut vals: Vec<Option<TypeId>> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Enter(cur) => match arena.get(cur) {
                Some(TypeNode::Record(rec)) => vals.push(rec.field(field)),
                Some(TypeNode::Union(arms)) => {
                    let live: Vec<TypeId> = arms
                        .iter()
                        .copied()
                        .filter(|&a| !is_atom_or_never(arena, a))
                        .collect();
                    if live.is_empty() {
                        vals.push(None);
                    } else {
                        work.push(Step::Finish(live.len(), true));
                        work.extend(live.into_iter().rev().map(Step::Enter));
                    }
                }
                Some(TypeNode::Inter(arms)) => {
                    let pos: Vec<TypeId> = arms
                        .iter()
                        .copied()
                        .filter(|&a| !matches!(arena.get(a), Some(TypeNode::Neg(_))))
                        .collect();
                    if pos.is_empty() {
                        vals.push(None);
                    } else {
                        work.push(Step::Finish(pos.len(), false));
                        work.extend(pos.into_iter().rev().map(Step::Enter));
                    }
                }
                Some(TypeNode::Diff(lhs, _)) => work.push(Step::Enter(*lhs)),
                _ => vals.push(None),
            },
            Step::Finish(n, require_all) => {
                let start = vals.len().saturating_sub(n);
                let res = agree_opts(vals.drain(start..), require_all);
                vals.push(res);
            }
        }
    }
    vals.pop().flatten()
}

fn agree_opts(iter: impl Iterator<Item = Option<TypeId>>, require_all: bool) -> Option<TypeId> {
    let mut agreed: Option<TypeId> = None;
    for v in iter {
        let Some(t) = v else {
            if require_all {
                return None;
            }
            continue;
        };
        match agreed {
            None => agreed = Some(t),
            Some(prev) if prev == t => {}
            Some(_) => return None,
        }
    }
    agreed
}

fn is_atom_or_never(arena: &TypeArena, ty: TypeId) -> bool {
    matches!(
        arena.get(ty),
        Some(
            TypeNode::Never | TypeNode::Atom(_) | TypeNode::AnyAtom | TypeNode::AtomPayload { .. }
        )
    )
}

pub(crate) fn emit_int_lit(
    ctx: &mut ZirLowerer<'_>,
    sym: SymId,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let raw = ctx.interner.resolve(sym).unwrap_or("");
    let n = parse_int_lexeme(raw, false).ok_or(ElabError::InvalidLiteral { kind: "int", span })?;
    vals.push(ctx.emit_const(ctx.cur_region, ConstVal::Int(n), fact, span));
    Ok(())
}

pub(crate) fn emit_rat_lit(
    ctx: &mut ZirLowerer<'_>,
    sym: SymId,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let raw = ctx.interner.resolve(sym).unwrap_or("");
    let r = parse_rat_lit(raw).ok_or(ElabError::InvalidLiteral { kind: "rat", span })?;
    vals.push(ctx.emit_const(ctx.cur_region, ConstVal::Rat(r), fact, span));
    Ok(())
}

pub(crate) fn emit_float_lit(
    ctx: &mut ZirLowerer<'_>,
    sym: SymId,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let raw = ctx.interner.resolve(sym).unwrap_or("");
    let err = ElabError::InvalidLiteral {
        kind: "float",
        span,
    };
    let (val, kind) = parse_float_lexeme(raw, false).ok_or(err)?;
    let c = match kind {
        FloatKind::F64 => ConstVal::F64(CanonF64::new(val)),
        _ => ConstVal::F32(CanonF32::new(val as f32)),
    };
    vals.push(ctx.emit_const(ctx.cur_region, c, fact, span));
    Ok(())
}

pub(crate) fn emit_str_lit(
    ctx: &mut ZirLowerer<'_>,
    sym: SymId,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let raw = ctx.interner.resolve(sym).unwrap_or("");
    let err = ElabError::InvalidLiteral {
        kind: "string",
        span,
    };
    let text = unescape_string_lit(raw).ok_or(err)?;
    let c = if fact.ty == ZirType::Bytes {
        ConstVal::Bytes(text.into_bytes())
    } else {
        ConstVal::Str(text)
    };
    vals.push(ctx.emit_const(ctx.cur_region, c, fact, span));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_num::Rat;

    #[test]
    fn literal_and_empty_domain_helpers_cover_all_edges() {
        assert_eq!(unescape_string_lit("\"\"\"hi\"\"\"").as_deref(), Some("hi"));
        assert_eq!(unescape_string_lit("raw").as_deref(), Some("raw"));
        assert_eq!(
            unescape_string_lit("\"\\n\\r\\t\\0\\\\\\\"\\x\"").as_deref(),
            Some("\n\r\t\0\\\"x")
        );
        assert_eq!(
            parse_rat_lit("-3r"),
            Rat::new(Int::from(-3), Int::one()).ok()
        );
        assert_eq!(
            parse_rat_lit("-0.5r"),
            Rat::new(Int::from(-1), Int::from(2)).ok()
        );
        let mut arena = TypeArena::new();
        let (x, y, err, it, bt) = (SymId(1), SymId(2), SymId(3), arena.int_ty, arena.bool_ty);
        let r1 = arena.record([(x, it), (y, bt)]);
        let r2 = arena.record([(x, bt)]);
        let z0 = arena.int_singleton(Int::zero());
        let r0 = arena.record([(x, z0)]);
        let ae = arena.atom(err);
        let (u, um) = (arena.union([r1, ae]), arena.union([r1, r2]));
        let (neg0, diff) = (arena.neg(r0), arena.diff(r1, r0));
        let inter = arena.inter([r1, neg0]);
        let get = |t, f| readonly_record_field_type(&arena, t, f);
        assert_eq!((get(u, x), get(um, x), get(um, y)), (Some(it), None, None));
        assert_eq!(
            (get(inter, x), get(diff, x), get(it, x)),
            (Some(it), Some(it), None)
        );
        assert_eq!(
            agree_opts([Some(it), None, Some(it)].into_iter(), false),
            Some(it)
        );
        assert_eq!(agree_opts([Some(it), Some(bt)].into_iter(), false), None);
    }
}
