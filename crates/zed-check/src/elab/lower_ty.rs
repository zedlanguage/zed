//! Iterative translation of semantic [`zed_types::TypeId`]s and `zed-domains`
//! bounds into explicit [`zed_zir::EdgeFact`] annotations, plus exact literal
//! decoders shared across ZIR and kernel lowering.

use zed_domains::{Bound, IntDomain, Interval};
use zed_intern::SymId;
use zed_num::{Int, Rat};
use zed_types::{FloatDomain, TypeArena, TypeId, TypeNode};
use zed_zir::{Congruence as ZirCongruence, DomainSummary, EdgeFact, IntInterval, ZirType};

use crate::lit::parse_int_lexeme;

/// Translates a semantic [`TypeId`] into an explicit [`EdgeFact`] carrying both
/// exact runtime representation (`ZirType`) and `zed-domains` refinement bounds
/// (`DomainSummary`), iteratively without native recursion.
#[must_use]
pub fn lower_type_to_edge_fact(arena: &TypeArena, root: TypeId) -> EdgeFact {
    let ty = lower_zir_type_iter(arena, root);
    let mut fact = EdgeFact::typed(ty);
    if let Some(dom) = extract_domain_summary(arena, root) {
        fact = fact.with_domain(dom);
    }
    fact
}

enum TyFrame {
    Array,
    Morphism,
    Tuple(usize),
    Record(Vec<SymId>),
    Union(usize),
    Fn { params: usize },
}

enum TyStep {
    Enter(TypeId),
    Finish(TyFrame),
}

fn lower_zir_type_iter(arena: &TypeArena, root: TypeId) -> ZirType {
    let mut work = vec![TyStep::Enter(root)];
    let mut vals: Vec<ZirType> = Vec::new();

    while let Some(step) = work.pop() {
        match step {
            TyStep::Enter(id) => enter_type_node(arena, id, &mut work, &mut vals),
            TyStep::Finish(frame) => finish_type_frame(frame, &mut vals),
        }
    }
    vals.pop().unwrap_or(ZirType::Unknown)
}

fn enter_type_node(arena: &TypeArena, id: TypeId, work: &mut Vec<TyStep>, vals: &mut Vec<ZirType>) {
    let Some(node) = arena.get(id) else {
        vals.push(ZirType::Unknown);
        return;
    };
    match node {
        TypeNode::Never | TypeNode::Unit => vals.push(ZirType::Unit),
        TypeNode::Any | TypeNode::Neg(_) => vals.push(ZirType::Unknown),
        TypeNode::Bool | TypeNode::BoolLit(_) => vals.push(ZirType::Bool),
        TypeNode::Int(_) => vals.push(ZirType::Int),
        TypeNode::Rat => vals.push(ZirType::Rat),
        TypeNode::Float(fd) => vals.push(match fd {
            FloatDomain::F64(_) => ZirType::F64,
            FloatDomain::F32(_) | FloatDomain::F16(_) | FloatDomain::Bf16(_) => ZirType::F32,
        }),
        TypeNode::Utf8String => vals.push(ZirType::Str),
        TypeNode::Bytes => vals.push(ZirType::Bytes),
        TypeNode::AnyAtom | TypeNode::AtomPayload { .. } => vals.push(ZirType::Atom(None)),
        TypeNode::Atom(sym) => vals.push(ZirType::Atom(Some(*sym))),
        TypeNode::Array(elem) | TypeNode::Set(elem) => {
            work.push(TyStep::Finish(TyFrame::Array));
            work.push(TyStep::Enter(*elem));
        }
        TypeNode::Morphism { key, val, .. } => {
            work.push(TyStep::Finish(TyFrame::Morphism));
            work.push(TyStep::Enter(*val));
            work.push(TyStep::Enter(*key));
        }
        TypeNode::Tuple(items) => {
            work.push(TyStep::Finish(TyFrame::Tuple(items.len())));
            for &it in items.iter().rev() {
                work.push(TyStep::Enter(it));
            }
        }
        TypeNode::Record(rec) => {
            let names: Vec<SymId> = rec.fields.iter().map(|f| f.name).collect();
            work.push(TyStep::Finish(TyFrame::Record(names)));
            for f in rec.fields.iter().rev() {
                work.push(TyStep::Enter(f.ty));
            }
        }
        TypeNode::Fn { params, ret } => {
            work.push(TyStep::Finish(TyFrame::Fn {
                params: params.len(),
            }));
            work.push(TyStep::Enter(*ret));
            for &p in params.iter().rev() {
                work.push(TyStep::Enter(p));
            }
        }
        TypeNode::Union(arms) => {
            work.push(TyStep::Finish(TyFrame::Union(arms.len())));
            for &a in arms.iter().rev() {
                work.push(TyStep::Enter(a));
            }
        }
        TypeNode::Inter(arms) => {
            let picked = pick_inter_representative(arena, arms);
            work.push(TyStep::Enter(picked));
        }
        TypeNode::Diff(lhs, _) => work.push(TyStep::Enter(*lhs)),
    }
}

fn finish_type_frame(frame: TyFrame, vals: &mut Vec<ZirType>) {
    match frame {
        TyFrame::Array => {
            let elem = vals.pop().unwrap_or(ZirType::Unknown);
            vals.push(ZirType::Array(Box::new(elem)));
        }
        TyFrame::Morphism => {
            let val = vals.pop().unwrap_or(ZirType::Unknown);
            let key = vals.pop().unwrap_or(ZirType::Unknown);
            vals.push(ZirType::Array(Box::new(ZirType::Tuple(vec![key, val]))));
        }
        TyFrame::Tuple(n) => {
            let start = vals.len().saturating_sub(n);
            let elems: Vec<ZirType> = vals.drain(start..).collect();
            if elems.is_empty() {
                vals.push(ZirType::Unit);
            } else {
                vals.push(ZirType::Tuple(elems));
            }
        }
        TyFrame::Record(names) => {
            let start = vals.len().saturating_sub(names.len());
            let ftys: Vec<ZirType> = vals.drain(start..).collect();
            vals.push(ZirType::Record(names.into_iter().zip(ftys).collect()));
        }
        TyFrame::Union(n) => {
            let start = vals.len().saturating_sub(n);
            let raw: Vec<ZirType> = vals.drain(start..).collect();
            let mut dedup: Vec<ZirType> = Vec::with_capacity(raw.len());
            for item in raw {
                if !dedup.contains(&item) {
                    dedup.push(item);
                }
            }
            match dedup.len() {
                0 => vals.push(ZirType::Unit),
                1 => {
                    if let Some(only) = dedup.pop() {
                        vals.push(only);
                    }
                }
                _ => vals.push(ZirType::Union(dedup)),
            }
        }
        TyFrame::Fn { params } => {
            let ret = vals.pop().unwrap_or(ZirType::Unknown);
            let start = vals.len().saturating_sub(params);
            let ps: Vec<ZirType> = vals.drain(start..).collect();
            vals.push(ZirType::Function {
                params: ps,
                results: vec![ret],
            });
        }
    }
}

fn pick_inter_representative(arena: &TypeArena, arms: &[TypeId]) -> TypeId {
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

enum IntExtract {
    NonInt,
    Empty,
    Unknown,
    Domain(IntDomain),
}

fn extract_int_domain(arena: &TypeArena, root: TypeId) -> IntExtract {
    let mut stack = vec![root];
    let mut acc: Option<IntDomain> = None;
    let mut saw_empty = false;
    while let Some(cur) = stack.pop() {
        let Some(node) = arena.get(cur) else {
            return IntExtract::Unknown;
        };
        match node {
            TypeNode::Never => saw_empty = true,
            TypeNode::Int(dom) => {
                acc = Some(match acc {
                    None => dom.clone(),
                    Some(prev) => prev.join(dom),
                });
            }
            TypeNode::Diff(lhs, _) => stack.push(*lhs),
            TypeNode::Union(arms) => stack.extend(arms.iter().copied()),
            TypeNode::Inter(arms) => match extract_inter_domain(arena, arms) {
                IntExtract::NonInt => {}
                IntExtract::Empty => saw_empty = true,
                IntExtract::Unknown => return IntExtract::Unknown,
                IntExtract::Domain(dom) => {
                    acc = Some(match acc {
                        None => dom,
                        Some(prev) => prev.join(&dom),
                    });
                }
            },
            TypeNode::Any | TypeNode::Neg(_) => return IntExtract::Unknown,
            _ => {}
        }
    }
    match acc {
        Some(dom) => IntExtract::Domain(dom),
        None if saw_empty => IntExtract::Empty,
        None => IntExtract::NonInt,
    }
}

fn extract_inter_domain(arena: &TypeArena, arms: &[TypeId]) -> IntExtract {
    let mut acc: Option<IntDomain> = None;
    for &arm in arms {
        match extract_int_domain(arena, arm) {
            IntExtract::Empty => return IntExtract::Empty,
            IntExtract::NonInt | IntExtract::Unknown => {}
            IntExtract::Domain(dom) => {
                acc = Some(match acc {
                    None => dom,
                    Some(prev) => match prev.meet(&dom, zed_num::DEFAULT_CRT_MAX_BITS) {
                        Ok(Some(m)) => m,
                        Ok(None) => return IntExtract::Empty,
                        Err(_) => prev,
                    },
                });
            }
        }
    }
    acc.map_or(IntExtract::NonInt, IntExtract::Domain)
}

fn extract_domain_summary(arena: &TypeArena, root: TypeId) -> Option<DomainSummary> {
    match extract_int_domain(arena, root) {
        IntExtract::Empty => Some(DomainSummary::bottom()),
        IntExtract::Domain(dom) => int_domain_to_summary(&dom),
        IntExtract::NonInt | IntExtract::Unknown => None,
    }
}

fn int_domain_to_summary(dom: &IntDomain) -> Option<DomainSummary> {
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

/// Unescapes a raw Zed string literal token (`"..."` or `"""..."""`).
pub fn unescape_string_lit(raw: &str) -> Option<String> {
    let inner = if raw.len() >= 6 && raw.starts_with("\"\"\"") && raw.ends_with("\"\"\"") {
        &raw[3..raw.len() - 3]
    } else if raw.len() >= 2 && raw.starts_with('"') && raw.ends_with('"') {
        &raw[1..raw.len() - 1]
    } else {
        raw
    };
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        if ch != '\\' {
            out.push(ch);
            continue;
        }
        let esc = chars.next()?;
        match esc {
            'n' => out.push('\n'),
            'r' => out.push('\r'),
            't' => out.push('\t'),
            '0' => out.push('\0'),
            '\\' => out.push('\\'),
            '"' => out.push('"'),
            other => out.push(other),
        }
    }
    Some(out)
}

/// Parses a Zed rational literal token (`3r`, `0.5r`, `1_000.25r`) into an exact [`Rat`].
#[must_use]
pub fn parse_rat_lit(raw: &str) -> Option<Rat> {
    let trimmed = raw.strip_suffix('r').unwrap_or(raw).replace('_', "");
    let (neg, body) = match trimmed.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, trimmed.as_str()),
    };
    if let Some((whole, frac)) = body.split_once('.') {
        let mut combined = String::with_capacity(whole.len() + frac.len());
        combined.push_str(whole);
        combined.push_str(frac);
        let num = parse_int_lexeme(&combined, neg)?;
        let mut den = Int::one();
        let ten = Int::from(10);
        for _ in 0..frac.len() {
            den = den.mul(&ten);
        }
        Rat::new(num, den).ok()
    } else {
        let num = parse_int_lexeme(body, neg)?;
        Rat::new(num, Int::one()).ok()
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

#[cfg(test)]
mod tests {
    use super::*;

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
