//! Immutable projected pattern-type sets for ZIR and `KernelOracle` lowering.
//!
//! Allows pattern lowering (which borrows [`zed_types::TypeArena`] immutably) to
//! project tuple elements, record fields, and atom payloads — and progressively
//! filter union variants after discriminating tests — without cloning or mutating
//! the type arena.

use zed_intern::{Interner, SymId};
use zed_syntax::ast::{AstArena, Pat, PatId};
use zed_types::{Carrier, CarrierMask, TypeArena, TypeId, TypeNode};

use crate::lit::parse_int_lexeme;

/// Semantic type set carried by a pattern scrutinee during lowering.
#[derive(Clone, Debug)]
pub(crate) enum PatType {
    Single(TypeId),
    Union(Vec<TypeId>),
}

#[derive(Clone, Copy)]
enum ProjKind {
    Tuple { arity: usize, index: usize },
    RecordField(SymId),
    AtomPayload(SymId),
}

impl PatType {
    #[must_use]
    pub(crate) const fn single(ty: TypeId) -> Self {
        Self::Single(ty)
    }

    fn from_members(arena: &TypeArena, mut items: Vec<TypeId>) -> Self {
        items.sort_unstable_by_key(|t| t.0);
        items.dedup();
        items.retain(|&t| t != arena.never);
        if items.contains(&arena.any) {
            return Self::Single(arena.any);
        }
        match items.len() {
            0 => Self::Single(arena.never),
            1 => Self::Single(items[0]),
            _ => Self::Union(items),
        }
    }

    fn as_slice(&self) -> &[TypeId] {
        match self {
            Self::Single(id) => std::slice::from_ref(id),
            Self::Union(items) => items.as_slice(),
        }
    }

    #[must_use]
    pub(crate) fn carriers(&self, arena: &TypeArena) -> CarrierMask {
        let mut mask = CarrierMask::EMPTY;
        for &id in self.as_slice() {
            mask = mask.union(arena.carriers(id));
        }
        mask
    }

    #[cfg(test)]
    #[must_use]
    pub(crate) fn is_any(&self, arena: &TypeArena) -> bool {
        self.as_slice()
            .iter()
            .any(|&id| matches!(arena.get(id), Some(TypeNode::Any)))
    }

    #[must_use]
    pub(crate) fn project_tuple_elem(&self, arena: &TypeArena, arity: usize, index: usize) -> Self {
        self.project(arena, ProjKind::Tuple { arity, index })
    }

    #[must_use]
    pub(crate) fn project_record_field(&self, arena: &TypeArena, field: SymId) -> Self {
        self.project(arena, ProjKind::RecordField(field))
    }

    #[must_use]
    pub(crate) fn project_atom_payload(&self, arena: &TypeArena, target: SymId) -> Self {
        self.project(arena, ProjKind::AtomPayload(target))
    }

    fn project(&self, arena: &TypeArena, kind: ProjKind) -> Self {
        let target_carrier = match kind {
            ProjKind::Tuple { .. } => Carrier::Tuple,
            ProjKind::RecordField(_) => Carrier::Struct,
            ProjKind::AtomPayload(_) => Carrier::Atom,
        };
        let mut out = Vec::new();
        let mut stack: Vec<TypeId> = self.as_slice().to_vec();
        while let Some(id) = stack.pop() {
            if !arena.carriers(id).contains(target_carrier) {
                continue;
            }
            let Some(node) = arena.get(id) else {
                continue;
            };
            match node {
                TypeNode::Any => return Self::Single(arena.any),
                TypeNode::Union(arms) => stack.extend(arms.iter().copied()),
                TypeNode::Diff(lhs, _) => stack.push(*lhs),
                TypeNode::Neg(_) => return Self::Single(arena.any),
                TypeNode::Inter(arms) => {
                    let mut pushed = false;
                    for &a in arms {
                        if !matches!(arena.get(a), Some(TypeNode::Neg(_)))
                            && arena.carriers(a).contains(target_carrier)
                        {
                            stack.push(a);
                            pushed = true;
                        }
                    }
                    if !pushed {
                        return Self::Single(arena.any);
                    }
                }
                other => {
                    let leaf = project_leaf(arena, other, kind);
                    if leaf == arena.any {
                        return Self::Single(arena.any);
                    }
                    if leaf != arena.never {
                        out.push(leaf);
                    }
                }
            }
        }
        Self::from_members(arena, out)
    }

    /// Returns `true` when `self` may inhabit bare `#target` (without payload).
    #[must_use]
    pub(crate) fn may_have_bare_atom(&self, arena: &TypeArena, target: SymId) -> bool {
        self.may_have_atom_kind(arena, target, false)
    }

    /// Returns `true` when `self` may inhabit payload-carrying `#target(..)`.
    #[must_use]
    pub(crate) fn may_have_atom_payload(&self, arena: &TypeArena, target: SymId) -> bool {
        self.may_have_atom_kind(arena, target, true)
    }

    fn may_have_atom_kind(&self, arena: &TypeArena, target: SymId, want_payload: bool) -> bool {
        let mut stack: Vec<TypeId> = self.as_slice().to_vec();
        while let Some(id) = stack.pop() {
            if !arena.carriers(id).contains(Carrier::Atom) {
                continue;
            }
            let Some(node) = arena.get(id) else {
                continue;
            };
            match node {
                TypeNode::Any | TypeNode::AnyAtom | TypeNode::Neg(_) => return true,
                TypeNode::Atom(sym) if !want_payload && *sym == target => return true,
                TypeNode::AtomPayload { tag, .. } if want_payload && *tag == target => return true,
                TypeNode::Union(arms) => stack.extend(arms.iter().copied()),
                TypeNode::Diff(lhs, _) => stack.push(*lhs),
                TypeNode::Inter(arms) => {
                    let mut pushed = false;
                    for &a in arms {
                        if !matches!(arena.get(a), Some(TypeNode::Neg(_)))
                            && arena.carriers(a).contains(Carrier::Atom)
                        {
                            stack.push(a);
                            pushed = true;
                        }
                    }
                    if !pushed {
                        return true;
                    }
                }
                _ => {}
            }
        }
        false
    }

    /// Narrows tuple union variants to those whose `index`-th slot can match `sub_pat`.
    #[must_use]
    pub(crate) fn filter_tuple_elem(
        &self,
        arena: &TypeArena,
        ast: &AstArena,
        interner: &Interner,
        arity: usize,
        index: usize,
        sub_pat: PatId,
    ) -> Self {
        let Some(leaves) = self.flatten_filterable_leaves(arena) else {
            return self.clone();
        };
        let mut kept = Vec::with_capacity(leaves.len());
        for id in leaves {
            if let Some(TypeNode::Tuple(elems)) = arena.get(id)
                && elems.len() == arity
                && let Some(&ety) = elems.get(index)
                && type_can_match_pat(arena, ast, interner, ety, sub_pat)
            {
                kept.push(id);
            }
        }
        if kept.is_empty() {
            self.clone()
        } else {
            Self::from_members(arena, kept)
        }
    }

    /// Narrows record union variants to those whose `field` can match `sub_pat`.
    #[must_use]
    pub(crate) fn filter_record_field(
        &self,
        arena: &TypeArena,
        ast: &AstArena,
        interner: &Interner,
        field: SymId,
        sub_pat: PatId,
    ) -> Self {
        let Some(leaves) = self.flatten_filterable_leaves(arena) else {
            return self.clone();
        };
        let mut kept = Vec::with_capacity(leaves.len());
        for id in leaves {
            if let Some(TypeNode::Record(rec)) = arena.get(id) {
                let ok = match rec.field(field) {
                    Some(fty) => type_can_match_pat(arena, ast, interner, fty, sub_pat),
                    None => rec.open,
                };
                if ok {
                    kept.push(id);
                }
            }
        }
        if kept.is_empty() {
            self.clone()
        } else {
            Self::from_members(arena, kept)
        }
    }

    fn flatten_filterable_leaves(&self, arena: &TypeArena) -> Option<Vec<TypeId>> {
        let mut out = Vec::new();
        let mut stack: Vec<TypeId> = self.as_slice().to_vec();
        while let Some(id) = stack.pop() {
            match arena.get(id)? {
                TypeNode::Any | TypeNode::Inter(_) | TypeNode::Neg(_) => return None,
                TypeNode::Union(arms) => stack.extend(arms.iter().copied()),
                TypeNode::Diff(lhs, _) => stack.push(*lhs),
                _ => out.push(id),
            }
        }
        Some(out)
    }
}

fn project_leaf(arena: &TypeArena, node: &TypeNode, kind: ProjKind) -> TypeId {
    match (kind, node) {
        (ProjKind::Tuple { arity, index }, TypeNode::Tuple(elems)) if elems.len() == arity => {
            elems.get(index).copied().unwrap_or(arena.never)
        }
        (ProjKind::AtomPayload(target), TypeNode::AtomPayload { tag, payload })
            if *tag == target =>
        {
            *payload
        }
        (ProjKind::AtomPayload(_), TypeNode::AnyAtom) => arena.any,
        (ProjKind::RecordField(field), TypeNode::Record(rec)) => match rec.field(field) {
            Some(t) => t,
            None if rec.open => arena.any,
            None => arena.never,
        },
        _ => arena.never,
    }
}

fn type_can_match_pat(
    arena: &TypeArena,
    ast: &AstArena,
    interner: &Interner,
    ty: TypeId,
    pid: PatId,
) -> bool {
    let Some(pat) = ast.pat(pid) else {
        return true;
    };
    match pat {
        Pat::Wild | Pat::Name(_) | Pat::Error => true,
        Pat::Atom {
            name,
            positional,
            fields,
        } => {
            let pt = PatType::single(ty);
            if positional.is_empty() && fields.is_empty() {
                pt.may_have_bare_atom(arena, *name)
            } else {
                pt.may_have_atom_payload(arena, *name)
            }
        }
        Pat::Bool(b) => {
            if !arena.carriers(ty).contains(Carrier::Bool) {
                return false;
            }
            match arena.get(ty) {
                Some(TypeNode::BoolLit(v)) => *v == *b,
                _ => true,
            }
        }
        Pat::Int { neg, text } => {
            if !arena.carriers(ty).contains(Carrier::Int) {
                return false;
            }
            if let Some(TypeNode::Int(dom)) = arena.get(ty)
                && let Some(raw) = interner.resolve(*text)
                && let Some(n) = parse_int_lexeme(raw, *neg)
            {
                return dom.contains(&n);
            }
            true
        }
        Pat::String(_) => arena.carriers(ty).contains(Carrier::Utf8String),
        Pat::Rat { .. } => arena.carriers(ty).contains(Carrier::Rat),
        Pat::Float { .. } => arena.carriers(ty).intersects(
            Carrier::F64
                .mask()
                .union(Carrier::F32.mask())
                .union(Carrier::F16.mask())
                .union(Carrier::Bf16.mask()),
        ),
        Pat::Range { .. } => arena.carriers(ty).contains(Carrier::Int),
        Pat::Tuple(_) => arena.carriers(ty).contains(Carrier::Tuple),
        Pat::Record(_) | Pat::Ctor { .. } => arena.carriers(ty).contains(Carrier::Struct),
        _ => true,
    }
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_span::{FileId, Span};
    use zed_syntax::ast::{Pat, PatId, RangeKind};
    use zed_syntax::parse_module;
    use zed_types::{Carrier, CarrierMask, TypeArena, TypeId};

    use super::PatType;

    #[test]
    fn pat_type_projections_atoms_and_filters_cover_all_edges() {
        let mut arena = TypeArena::new();
        let mut interner = Interner::new();
        let (a, b, f_x, f_y) = (
            interner.intern("a"),
            interner.intern("b"),
            interner.intern("x"),
            interner.intern("y"),
        );
        let bare_a = arena.atom(a);
        let pay_a = arena.atom_payload(a, arena.int_ty);
        let diff_a = arena.diff(pay_a, bare_a);
        let neg_bool = arena.neg(arena.bool_ty);
        let neg_a = arena.neg(bare_a);
        let inter_pos = arena.inter([arena.any_atom, neg_a]);
        let neg_int = arena.neg(arena.int_ty);
        let inter_neg = arena.inter([neg_bool, neg_int]);
        let closed_rec = arena.closed_record([(f_x, arena.int_ty)]);
        let open_rec = arena.record([(f_x, arena.int_ty)]);

        let pa = |t: TypeId| PatType::single(t).project_atom_payload(&arena, a);
        assert_eq!(pa(diff_a).carriers(&arena), Carrier::Int.mask());
        for t in [neg_bool, inter_pos, inter_neg, arena.any_atom] {
            assert!(pa(t).is_any(&arena));
        }
        assert_eq!(
            PatType::single(closed_rec)
                .project_record_field(&arena, f_y)
                .carriers(&arena),
            CarrierMask::EMPTY
        );
        assert!(
            PatType::single(open_rec)
                .project_record_field(&arena, f_y)
                .is_any(&arena)
        );
        assert!(PatType::from_members(&arena, vec![arena.any, arena.int_ty]).is_any(&arena));
        assert!(PatType::single(diff_a).may_have_atom_payload(&arena, a));
        assert!(!PatType::single(diff_a).may_have_bare_atom(&arena, b));
        assert!(PatType::single(inter_pos).may_have_atom_payload(&arena, a));
        assert!(PatType::single(inter_neg).may_have_bare_atom(&arena, a));

        let mut parsed = parse_module(FileId(0), "f(x: int) -> int = x;", &mut interner);
        let sp = Span::synthetic();
        let p_true = parsed.arena.alloc_pat(Pat::Bool(true), sp);
        let s5 = interner.intern("5");
        let p_int_5 = parsed.arena.alloc_pat(
            Pat::Int {
                neg: false,
                text: s5,
            },
            sp,
        );
        let p_pay_a = parsed.arena.alloc_pat(
            Pat::Atom {
                name: a,
                positional: vec![p_true],
                fields: vec![],
            },
            sp,
        );
        let p_tup = parsed.arena.alloc_pat(Pat::Tuple(vec![]), sp);
        let p_rec = parsed.arena.alloc_pat(Pat::Record(vec![]), sp);
        let p_rng = parsed.arena.alloc_pat(
            Pat::Range {
                low: p_int_5,
                kind: RangeKind::Through,
                high: None,
            },
            sp,
        );
        let p_str = parsed.arena.alloc_pat(Pat::String(a), sp);
        let s1r = interner.intern("1r");
        let p_rat = parsed.arena.alloc_pat(
            Pat::Rat {
                neg: false,
                text: s1r,
            },
            sp,
        );
        let s1f = interner.intern("1.0");
        let p_flt = parsed.arena.alloc_pat(
            Pat::Float {
                neg: false,
                text: s1f,
            },
            sp,
        );

        let t1 = arena.tuple([arena.bool_lit(true), arena.int_ty]);
        let t2 = arena.tuple([arena.bool_lit(false), arena.str_ty]);
        let t3 = arena.tuple([pay_a, closed_rec]);
        let int_or_str = arena.union([arena.int_ty, arena.str_ty]);
        let t4 = arena.tuple([int_or_str, arena.f64_ty]);
        let tu = arena.union([t1, t2, t3, t4]);
        let diff_tu = arena.diff(tu, t2);
        let diff_rec = arena.diff(closed_rec, open_rec);

        let ft = |t: TypeId, i: usize, p: PatId| {
            PatType::single(t).filter_tuple_elem(&arena, &parsed.arena, &interner, 2, i, p)
        };
        let fr = |t: TypeId, f, p: PatId| {
            PatType::single(t).filter_record_field(&arena, &parsed.arena, &interner, f, p)
        };
        for (fi, fp, pi, exp) in [
            (0, p_true, 1, Carrier::Int),
            (0, p_pay_a, 1, Carrier::Struct),
            (1, p_rec, 0, Carrier::Atom),
            (0, p_int_5, 1, Carrier::F64),
            (1, p_str, 0, Carrier::Bool),
            (1, p_flt, 1, Carrier::F64),
        ] {
            let proj = ft(tu, fi, fp).project_tuple_elem(&arena, 2, pi);
            assert_eq!(proj.carriers(&arena), exp.mask());
        }
        assert_eq!(ft(tu, 1, p_rat).carriers(&arena), Carrier::Tuple.mask());
        assert_eq!(ft(tu, 0, p_tup).carriers(&arena), Carrier::Tuple.mask());
        assert_eq!(
            ft(diff_tu, 1, PatId(u32::MAX)).carriers(&arena),
            Carrier::Tuple.mask()
        );
        assert_eq!(
            fr(diff_rec, f_x, p_rng).carriers(&arena),
            Carrier::Struct.mask()
        );
        assert!(fr(arena.any, f_x, p_true).is_any(&arena));
        assert_eq!(
            fr(closed_rec, f_y, p_true).carriers(&arena),
            Carrier::Struct.mask()
        );
    }
}
