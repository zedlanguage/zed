//! Arena-backed hash-consed set-theoretic types, subtyping, and canonical printing.
//!
//! Types are immutable values stored in a [`TypeArena`] and referenced by `Copy`
//! [`TypeId`] handles—zero `thread_local!` caches, zero `Rc`, and zero interior
//! mutability inside hash keys.

use zed_domains::{Bound, Interval};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};

/// Compact `Copy` handle for an interned type inside [`TypeArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeId(pub u32);

/// Structural representation of a canonical type node.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TypeNode {
    /// Bottom type (`Never` / empty set).
    Never,
    /// Top type (`Any` / universal set).
    Any,
    /// Unit type `()`.
    Unit,
    /// Boolean type `bool`.
    Bool,
    /// Refined integer interval `int[lo..=hi]`.
    Int(Interval),
    /// Exact rational `rat`.
    Rat,
    /// Canonical `f64`.
    F64,
    /// UTF-8 string `Utf8String`.
    Str,
    /// Bare atom singleton `#name`.
    Atom(SymId),
    /// Fixed-length tuple `(T0, T1, ...)`.
    Tuple(Vec<TypeId>),
    /// Set-theoretic union `A | B | ...` (canonicalized sorted & deduplicated).
    Union(Vec<TypeId>),
    /// Set-theoretic intersection `A & B & ...` (canonicalized sorted & deduplicated).
    Inter(Vec<TypeId>),
    /// Set-theoretic complement `!T`.
    Neg(TypeId),
    /// Function type `(P0, ...) -> R`.
    Arrow {
        /// Parameter types.
        params: Vec<TypeId>,
        /// Return type.
        ret: TypeId,
    },
    /// Morphism / map type `K -> V` or partial `K ->? V`.
    Morphism {
        /// Key type.
        key: TypeId,
        /// Value type.
        val: TypeId,
        /// Whether keys may be absent (`->?`).
        partial: bool,
    },
}

/// Owning hash-consed arena for all types in a compilation session.
#[derive(Clone, Debug)]
pub struct TypeArena {
    nodes: Vec<TypeNode>,
    dedup: FastHashMap<TypeNode, TypeId>,
    /// Pre-interned `Never` handle.
    pub never: TypeId,
    /// Pre-interned `Any` handle.
    pub any: TypeId,
    /// Pre-interned `Unit` handle.
    pub unit: TypeId,
    /// Pre-interned `Bool` handle.
    pub bool_ty: TypeId,
    /// Pre-interned unconstrained `int` handle.
    pub int_ty: TypeId,
}

impl Default for TypeArena {
    fn default() -> Self {
        Self::new()
    }
}

impl TypeArena {
    /// Creates a new type arena pre-populated with primitive base types.
    #[must_use]
    pub fn new() -> Self {
        let mut arena = Self {
            nodes: Vec::new(),
            dedup: FastHashMap::default(),
            never: TypeId(0),
            any: TypeId(0),
            unit: TypeId(0),
            bool_ty: TypeId(0),
            int_ty: TypeId(0),
        };
        arena.never = arena.intern(TypeNode::Never);
        arena.any = arena.intern(TypeNode::Any);
        arena.unit = arena.intern(TypeNode::Unit);
        arena.bool_ty = arena.intern(TypeNode::Bool);
        arena.int_ty = arena.intern(TypeNode::Int(Interval::top()));
        arena
    }

    /// Interns `node`, returning its unique canonical [`TypeId`].
    pub fn intern(&mut self, node: TypeNode) -> TypeId {
        if let Some(&existing) = self.dedup.get(&node) {
            return existing;
        }
        let id = TypeId(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX));
        self.nodes.push(node.clone());
        self.dedup.insert(node, id);
        id
    }

    /// Interns a refined integer interval type (collapsing empty intervals to `Never`).
    pub fn int_interval(&mut self, interval: Interval) -> TypeId {
        if interval.is_empty() {
            self.never
        } else {
            self.intern(TypeNode::Int(interval))
        }
    }

    /// Interns a canonical union of `members`.
    pub fn union(&mut self, mut members: Vec<TypeId>) -> TypeId {
        members.retain(|&id| id != self.never);
        if members.contains(&self.any) {
            return self.any;
        }
        members.sort_unstable();
        members.dedup();
        match members.as_slice() {
            [] => self.never,
            [only] => *only,
            _ => self.intern(TypeNode::Union(members)),
        }
    }

    /// Borrows the [`TypeNode`] for `id`.
    #[must_use]
    pub fn get(&self, id: TypeId) -> Option<&TypeNode> {
        self.nodes.get(id.0 as usize)
    }

    /// Structural subtyping check `sub <: sup` for the core type fragment.
    #[must_use]
    pub fn is_subtype(&self, sub: TypeId, sup: TypeId) -> bool {
        if sub == sup || sub == self.never || sup == self.any {
            return true;
        }
        let (Some(a), Some(b)) = (self.get(sub), self.get(sup)) else {
            return false;
        };
        match (a, b) {
            (TypeNode::Int(i1), TypeNode::Int(i2)) => i1.is_subset_of(i2),
            (TypeNode::Union(ms), _) => ms.iter().all(|&m| self.is_subtype(m, sup)),
            (_, TypeNode::Union(ms)) => ms.iter().any(|&m| self.is_subtype(sub, m)),
            (TypeNode::Tuple(ts1), TypeNode::Tuple(ts2)) if ts1.len() == ts2.len() => {
                ts1.iter().zip(ts2).all(|(&x, &y)| self.is_subtype(x, y))
            }
            (
                TypeNode::Arrow {
                    params: p1,
                    ret: r1,
                },
                TypeNode::Arrow {
                    params: p2,
                    ret: r2,
                },
            ) if p1.len() == p2.len() => {
                p1.iter().zip(p2).all(|(&x, &y)| self.is_subtype(y, x)) && self.is_subtype(*r1, *r2)
            }
            _ => false,
        }
    }

    /// Formats `id` in canonical Zed surface type notation.
    #[must_use]
    pub fn format_type(&self, id: TypeId, interner: &Interner) -> String {
        let Some(node) = self.get(id) else {
            return "<invalid-type>".to_owned();
        };
        match node {
            TypeNode::Never => "Never".to_owned(),
            TypeNode::Any => "Any".to_owned(),
            TypeNode::Unit => "()".to_owned(),
            TypeNode::Bool => "bool".to_owned(),
            TypeNode::Int(Interval::Empty) => "Never".to_owned(),
            TypeNode::Int(Interval::Range {
                lo: Bound::NegInf,
                hi: Bound::PosInf,
            }) => "int".to_owned(),
            TypeNode::Int(Interval::Range { lo, hi }) => {
                let lo_s = match lo {
                    Bound::NegInf => String::new(),
                    Bound::Finite(n) => n.to_string(),
                    Bound::PosInf => "+inf".to_owned(),
                };
                let hi_s = match hi {
                    Bound::PosInf => String::new(),
                    Bound::Finite(n) => format!("={n}"),
                    Bound::NegInf => "-inf".to_owned(),
                };
                format!("int[{lo_s}..{hi_s}]")
            }
            TypeNode::Rat => "rat".to_owned(),
            TypeNode::F64 => "f64".to_owned(),
            TypeNode::Str => "Utf8String".to_owned(),
            TypeNode::Atom(sym) => {
                let name = interner.resolve(*sym).unwrap_or("?");
                format!("#{name}")
            }
            TypeNode::Tuple(items) => {
                let parts: Vec<String> = items
                    .iter()
                    .map(|&t| self.format_type(t, interner))
                    .collect();
                format!("({})", parts.join(", "))
            }
            TypeNode::Union(items) => {
                let parts: Vec<String> = items
                    .iter()
                    .map(|&t| self.format_type(t, interner))
                    .collect();
                parts.join(" | ")
            }
            TypeNode::Inter(items) => {
                let parts: Vec<String> = items
                    .iter()
                    .map(|&t| self.format_type(t, interner))
                    .collect();
                parts.join(" & ")
            }
            TypeNode::Neg(inner) => format!("!{}", self.format_type(*inner, interner)),
            TypeNode::Arrow { params, ret } => {
                let ps: Vec<String> = params
                    .iter()
                    .map(|&t| self.format_type(t, interner))
                    .collect();
                format!(
                    "({}) -> {}",
                    ps.join(", "),
                    self.format_type(*ret, interner)
                )
            }
            TypeNode::Morphism { key, val, partial } => {
                let arrow = if *partial { "->?" } else { "->" };
                format!(
                    "{} {arrow} {}",
                    self.format_type(*key, interner),
                    self.format_type(*val, interner)
                )
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use zed_num::Int;

    use super::*;

    #[test]
    fn hash_consing_subtyping_and_printing_cover_all_nodes() {
        let mut interner = Interner::new();
        let mut types = TypeArena::default();
        assert_eq!(types.int_interval(Interval::Empty), types.never);
        assert_eq!(types.union(vec![]), types.never);
        assert_eq!(types.union(vec![types.int_ty]), types.int_ty);
        assert_eq!(types.union(vec![types.int_ty, types.any]), types.any);

        let pos = types.int_interval(Interval::closed(
            Bound::Finite(Int::from(1)),
            Bound::Finite(Int::from(10)),
        ));
        let pos_dup = types.int_interval(Interval::closed(
            Bound::Finite(Int::from(1)),
            Bound::Finite(Int::from(10)),
        ));
        assert_eq!(pos, pos_dup);
        assert!(types.is_subtype(types.never, pos));
        assert!(types.is_subtype(pos, types.any));
        assert!(types.is_subtype(pos, types.int_ty));
        assert!(!types.is_subtype(types.int_ty, pos));
        assert!(!types.is_subtype(TypeId(999), types.int_ty));
        assert!(!types.is_subtype(types.bool_ty, types.int_ty));

        let err = types.intern(TypeNode::Atom(interner.intern("divByZero")));
        let res = types.union(vec![pos, err]);
        let wide = types.union(vec![types.int_ty, err]);
        assert!(types.is_subtype(pos, res));
        assert!(types.is_subtype(res, wide));
        assert_eq!(
            types.format_type(res, &interner),
            "int[1..=10] | #divByZero"
        );

        let tup_sub = types.intern(TypeNode::Tuple(vec![pos, types.bool_ty]));
        let tup_sup = types.intern(TypeNode::Tuple(vec![types.int_ty, types.bool_ty]));
        assert!(types.is_subtype(tup_sub, tup_sup));
        assert!(!types.is_subtype(tup_sup, tup_sub));

        let fn_sub = types.intern(TypeNode::Arrow {
            params: vec![types.int_ty],
            ret: pos,
        });
        let fn_sup = types.intern(TypeNode::Arrow {
            params: vec![pos],
            ret: types.int_ty,
        });
        assert!(types.is_subtype(fn_sub, fn_sup));
        assert!(!types.is_subtype(fn_sup, fn_sub));

        let rat = types.intern(TypeNode::Rat);
        let f64_ty = types.intern(TypeNode::F64);
        let str_ty = types.intern(TypeNode::Str);
        let inter = types.intern(TypeNode::Inter(vec![types.int_ty, pos]));
        let neg = types.intern(TypeNode::Neg(err));
        let map_tot = types.intern(TypeNode::Morphism {
            key: str_ty,
            val: types.int_ty,
            partial: false,
        });
        let map_part = types.intern(TypeNode::Morphism {
            key: str_ty,
            val: types.int_ty,
            partial: true,
        });
        let half_lo =
            types.int_interval(Interval::closed(Bound::NegInf, Bound::Finite(Int::from(5))));
        let half_hi =
            types.int_interval(Interval::closed(Bound::Finite(Int::from(0)), Bound::PosInf));
        let raw_empty = types.intern(TypeNode::Int(Interval::Empty));

        assert_eq!(types.format_type(types.never, &interner), "Never");
        assert_eq!(types.format_type(types.any, &interner), "Any");
        assert_eq!(types.format_type(types.unit, &interner), "()");
        assert_eq!(types.format_type(types.bool_ty, &interner), "bool");
        assert_eq!(types.format_type(types.int_ty, &interner), "int");
        assert_eq!(types.format_type(raw_empty, &interner), "Never");
        assert_eq!(types.format_type(half_lo, &interner), "int[..=5]");
        assert_eq!(types.format_type(half_hi, &interner), "int[0..]");
        assert_eq!(types.format_type(rat, &interner), "rat");
        assert_eq!(types.format_type(f64_ty, &interner), "f64");
        assert_eq!(types.format_type(str_ty, &interner), "Utf8String");
        assert_eq!(types.format_type(tup_sub, &interner), "(int[1..=10], bool)");
        assert_eq!(types.format_type(inter, &interner), "int & int[1..=10]");
        assert_eq!(types.format_type(neg, &interner), "!#divByZero");
        assert_eq!(types.format_type(fn_sub, &interner), "(int) -> int[1..=10]");
        assert_eq!(types.format_type(map_tot, &interner), "Utf8String -> int");
        assert_eq!(types.format_type(map_part, &interner), "Utf8String ->? int");
        assert_eq!(types.format_type(TypeId(999), &interner), "<invalid-type>");
    }
}
