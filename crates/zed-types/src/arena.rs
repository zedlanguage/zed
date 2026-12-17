//! Flat owning hash-consed [`TypeArena`], `Copy` [`TypeId`] handle, and
//! canonical [`TypeNode`] representation.
//!
//! Each distinct [`TypeNode`] is stored in a `zed_ds::Arena` and deduplicated
//! via `hashbrown::HashTable<TypeId>` with a deterministic `FxBuildHasher`
//! (except mutually recursive `mu_group` member nodes, which are allocated
//! directly without hash-consing so each member keeps a distinct [`TypeId`]).
//! Zero `.clone()` on interning, zero `Rc`/`Arc`, zero `thread_local!`.

use std::fmt;
use std::hash::BuildHasher;

use hashbrown::HashTable;
use rustc_hash::FxBuildHasher;
use zed_domains::IntDomain;
use zed_ds::{Arena, Id};
use zed_hash::FastHashMap;
use zed_intern::SymId;

use crate::arena_ops::{build_diff, build_inter, build_union};
use crate::arena_repr::compute_node_carriers;
pub(crate) use crate::arena_repr::is_int_top;
use crate::carrier::CarrierMask;
use crate::error::TypeRefusal;
use crate::float_domain::{FloatDomain, FloatKind};
use crate::mu::{MuGroupData, MuGroupEqs, MuMeta, compute_mu_meta, drain_pending_mu_unfoldings};
use crate::mu_check::is_contractive_mu;
use crate::record::RecordType;

/// Compact `Copy` handle for an interned type inside [`TypeArena`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeId(pub u32);

impl TypeId {
    /// Returns the zero-based `usize` arena slot index.
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

impl Id for TypeId {
    #[inline]
    fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    #[inline]
    fn to_u32(self) -> u32 {
        self.0
    }
}

impl fmt::Display for TypeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "t{}", self.0)
    }
}

/// Structural representation of a canonical set-theoretic type node.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TypeNode {
    /// Bottom type (`never` / empty set `∅`).
    Never,
    /// Top type (`any` / universal set).
    Any,
    /// Unit type `()`.
    Unit,
    /// Full boolean type `bool` (`false | true`).
    Bool,
    /// Singleton boolean literal `true` or `false`.
    BoolLit(bool),
    /// Non-empty refined integer domain (`Interval × Congruence × FiniteSet`).
    Int(IntDomain),
    /// Exact rational type `rat`.
    Rat,
    /// Non-empty IEEE 754 `totalOrder` floating-point interval (`f16`/`bf16`/`f32`/`f64`).
    Float(FloatDomain),
    /// Immutable UTF-8 string `Utf8String`.
    Utf8String,
    /// Immutable byte slice `Bytes`.
    Bytes,
    /// Universal atom carrier `#_` (every bare or payload-carrying atom).
    AnyAtom,
    /// Bare singleton atom `#tag` (no payload).
    Atom(SymId),
    /// Payload-carrying atom `#tag(payload)` (use `payload = arena.any` for `#tag(..)`).
    AtomPayload {
        /// Interned atom tag name.
        tag: SymId,
        /// Non-empty payload type.
        payload: TypeId,
    },
    /// Fixed-length tuple `(T0, T1, ...)`.
    Tuple(Box<[TypeId]>),
    /// Structural record / struct `{ f1: T1, ... }` (open or closed).
    Record(RecordType),
    /// First-class function type `(P0, ...) -> R`.
    Fn {
        /// Parameter types (contravariant).
        params: Box<[TypeId]>,
        /// Return type (covariant).
        ret: TypeId,
    },
    /// Indexed array / persistent vector type `[T]` with optional non-negative length refinement.
    Array {
        /// Element type (covariant).
        elem: TypeId,
        /// Optional non-negative length domain (`None` means unconstrained `int[0..]`).
        len: Option<IntDomain>,
    },
    /// Self-map set type `Set(T)`.
    Set(TypeId),
    /// Two-bound morphism / map type `(guarantee .. permission) -> val`.
    Morphism {
        /// Keys statically guaranteed present (`L`, contravariant).
        guarantee: TypeId,
        /// Keys statically permitted present (`U`, covariant).
        permission: TypeId,
        /// Value codomain (`V`, covariant).
        val: TypeId,
        /// Whether domain cardinality is statically guaranteed finite (`Map(K, V)`).
        finite: bool,
    },
    /// First-class bijective map type `K <-> V` (`total` guarantees both forward and inverse totality).
    BiMap {
        /// Key domain type.
        key: TypeId,
        /// Value codomain type.
        val: TypeId,
        /// True when all keys in `key` and all values in `val` are statically guaranteed present.
        total: bool,
    },
    /// Ordered interval range type `Range(T)` (finite or unbounded open `a..`).
    Range {
        /// Element domain type (covariant).
        elem: TypeId,
        /// Whether this range is statically guaranteed finite (`a..=b`, `a..<b`).
        finite: bool,
    },
    /// Canonical set-theoretic union `A | B | ...` (sorted deduplicated `TypeId`s).
    Union(Box<[TypeId]>),
    /// Canonical set-theoretic intersection `A & B & ...` (sorted deduplicated `TypeId`s).
    Inter(Box<[TypeId]>),
    /// Set-theoretic complement `!T` within `any`.
    Neg(TypeId),
    /// Set-theoretic difference `A \ B` (semantically identical to `A & !B`).
    Diff(TypeId, TypeId),
    /// Bound de Bruijn recursive type variable (`0` = innermost enclosing `Mu`).
    MuVar(u32),
    /// Contractive, regular recursive type `mu X. body` (`name` is a display hint;
    /// structural subtyping ignores `name`).
    Mu {
        /// Optional surface display name hint (`None` prints canonical `X0`, `X1`, ...).
        name: Option<SymId>,
        /// Recursive body referencing this binder via `TypeNode::MuVar(0)`.
        body: TypeId,
    },
}

/// Owning hash-consed arena for all types in a compilation unit or session.
#[derive(Clone, Debug)]
pub struct TypeArena {
    pub(crate) nodes: Arena<TypeId, TypeNode>,
    pub(crate) carriers: Vec<CarrierMask>,
    pub(crate) full_carriers: Vec<CarrierMask>,
    pub(crate) mu_meta: Vec<MuMeta>,
    pub(crate) mu_unfolded: FastHashMap<TypeId, TypeId>,
    pub(crate) mu_groups: Vec<MuGroupData>,
    pub(crate) mu_member_of: FastHashMap<TypeId, (u32, u32)>,
    pub(crate) mu_group_table: FastHashMap<MuGroupEqs, u32>,
    table: HashTable<TypeId>,
    pub(crate) max_nodes: usize,
    pub(crate) overflowed: bool,
    /// Pre-interned `never` handle.
    pub never: TypeId,
    /// Pre-interned `any` handle.
    pub any: TypeId,
    /// Pre-interned `()` unit handle.
    pub unit: TypeId,
    /// Pre-interned `bool` handle.
    pub bool_ty: TypeId,
    /// Pre-interned `true` literal type handle.
    pub bool_true: TypeId,
    /// Pre-interned `false` literal type handle.
    pub bool_false: TypeId,
    /// Pre-interned unconstrained `int` handle.
    pub int_ty: TypeId,
    /// Pre-interned `rat` handle.
    pub rat_ty: TypeId,
    /// Pre-interned unconstrained `f16` handle.
    pub f16_ty: TypeId,
    /// Pre-interned unconstrained `bf16` handle.
    pub bf16_ty: TypeId,
    /// Pre-interned unconstrained `f32` handle.
    pub f32_ty: TypeId,
    /// Pre-interned unconstrained `f64` handle.
    pub f64_ty: TypeId,
    /// Pre-interned `Utf8String` handle.
    pub str_ty: TypeId,
    /// Pre-interned `Bytes` handle.
    pub bytes_ty: TypeId,
    /// Pre-interned universal atom `#_` handle.
    pub any_atom: TypeId,
    /// Pre-interned universal structural record `{..}` handle.
    pub any_struct: TypeId,
}

impl Default for TypeArena {
    fn default() -> Self {
        Self::new()
    }
}

impl TypeArena {
    /// Creates a new type arena pre-populated with all primitive base types.
    #[must_use]
    pub fn new() -> Self {
        Self::with_max_nodes(u32::MAX as usize)
    }

    /// Creates a new type arena capped at `max_nodes` entries (clamped to the
    /// 16 pre-interned primitives and `u32::MAX`) so capacity overflow can be
    /// bounded and verified deterministically.
    #[must_use]
    pub fn with_max_nodes(max_nodes: usize) -> Self {
        let cap = max_nodes.clamp(16, u32::MAX as usize);
        let mut arena = Self {
            nodes: Arena::with_capacity(32),
            carriers: Vec::with_capacity(32),
            full_carriers: Vec::with_capacity(32),
            mu_meta: Vec::with_capacity(32),
            mu_unfolded: FastHashMap::default(),
            mu_groups: Vec::new(),
            mu_member_of: FastHashMap::default(),
            mu_group_table: FastHashMap::default(),
            table: HashTable::with_capacity(32),
            max_nodes: cap,
            overflowed: false,
            never: TypeId(0),
            any: TypeId(0),
            unit: TypeId(0),
            bool_ty: TypeId(0),
            bool_true: TypeId(0),
            bool_false: TypeId(0),
            int_ty: TypeId(0),
            rat_ty: TypeId(0),
            f16_ty: TypeId(0),
            bf16_ty: TypeId(0),
            f32_ty: TypeId(0),
            f64_ty: TypeId(0),
            str_ty: TypeId(0),
            bytes_ty: TypeId(0),
            any_atom: TypeId(0),
            any_struct: TypeId(0),
        };
        arena.never = arena.intern_raw(TypeNode::Never);
        arena.any = arena.intern_raw(TypeNode::Any);
        arena.unit = arena.intern_raw(TypeNode::Unit);
        arena.bool_ty = arena.intern_raw(TypeNode::Bool);
        arena.bool_true = arena.intern_raw(TypeNode::BoolLit(true));
        arena.bool_false = arena.intern_raw(TypeNode::BoolLit(false));
        arena.int_ty = arena.intern_raw(TypeNode::Int(IntDomain::top()));
        arena.rat_ty = arena.intern_raw(TypeNode::Rat);
        arena.f16_ty = arena.intern_raw(TypeNode::Float(FloatDomain::top(FloatKind::F16)));
        arena.bf16_ty = arena.intern_raw(TypeNode::Float(FloatDomain::top(FloatKind::Bf16)));
        arena.f32_ty = arena.intern_raw(TypeNode::Float(FloatDomain::top(FloatKind::F32)));
        arena.f64_ty = arena.intern_raw(TypeNode::Float(FloatDomain::top(FloatKind::F64)));
        arena.str_ty = arena.intern_raw(TypeNode::Utf8String);
        arena.bytes_ty = arena.intern_raw(TypeNode::Bytes);
        arena.any_atom = arena.intern_raw(TypeNode::AnyAtom);
        arena.any_struct = arena.intern_raw(TypeNode::Record(RecordType {
            fields: Box::new([]),
            open: true,
        }));
        arena
    }

    /// Returns the number of interned type nodes stored in this arena.
    #[must_use]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Returns `true` when the arena has no nodes (always `false` after [`Self::new`]).
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// Borrows the canonical [`TypeNode`] for `id`, or `None` if out of bounds.
    #[must_use]
    pub fn get(&self, id: TypeId) -> Option<&TypeNode> {
        self.nodes.get(id)
    }

    /// Returns the over-approximated [`CarrierMask`] of values that may inhabit `id` in `O(1)`.
    #[must_use]
    pub fn carriers(&self, id: TypeId) -> CarrierMask {
        self.carriers
            .get(id.index())
            .copied()
            .unwrap_or(CarrierMask::EMPTY)
    }

    /// Returns the under-approximated [`CarrierMask`] of carriers completely covered by `id` in `O(1)`.
    #[must_use]
    pub fn full_carriers(&self, id: TypeId) -> CarrierMask {
        self.full_carriers
            .get(id.index())
            .copied()
            .unwrap_or(CarrierMask::EMPTY)
    }

    /// Returns `true` if any interning operation exhausted this arena's handle capacity.
    #[must_use]
    pub const fn has_overflowed(&self) -> bool {
        self.overflowed
    }

    /// Returns `Err(`[`TypeRefusal`]`)` if this arena has overflowed handle capacity.
    pub fn check_capacity(&self) -> Result<(), TypeRefusal> {
        if self.overflowed {
            Err(TypeRefusal::capacity_overflow("type arena"))
        } else {
            Ok(())
        }
    }

    /// Interns `node`, returning its canonical [`TypeId`] or [`TypeRefusal`] on capacity overflow.
    pub fn try_intern(&mut self, node: TypeNode) -> Result<TypeId, TypeRefusal> {
        match node {
            TypeNode::Float(fd) if fd.is_empty() => Ok(self.never),
            TypeNode::AtomPayload { payload, .. } if payload == self.never => Ok(self.never),
            TypeNode::Tuple(ref elems) if elems.is_empty() => Ok(self.unit),
            TypeNode::Tuple(ref elems) if elems.contains(&self.never) => Ok(self.never),
            TypeNode::Record(ref rec) if rec.fields.iter().any(|f| f.ty == self.never) => {
                Ok(self.never)
            }
            TypeNode::Neg(inner) => self.try_neg(inner),
            other => self.try_intern_raw(other),
        }
    }

    /// Interns `node`, returning its unique canonical [`TypeId`].
    ///
    /// On handle-capacity exhaustion, records an overflow flag (causing
    /// [`Self::check_capacity`] and semantic emptiness queries to return
    /// [`TypeRefusal`]) rather than silently accepting unsound verdicts.
    pub fn intern(&mut self, node: TypeNode) -> TypeId {
        self.try_intern(node).unwrap_or(self.never)
    }

    pub(crate) fn try_intern_raw(&mut self, node: TypeNode) -> Result<TypeId, TypeRefusal> {
        let mut pending_unfold = Vec::new();
        let id = self.try_intern_raw_node(node, &mut pending_unfold)?;
        if !pending_unfold.is_empty() {
            drain_pending_mu_unfoldings(self, &mut pending_unfold)?;
        }
        Ok(id)
    }

    pub(crate) fn try_intern_raw_node(
        &mut self,
        node: TypeNode,
        pending_unfold: &mut Vec<TypeId>,
    ) -> Result<TypeId, TypeRefusal> {
        let hash = FxBuildHasher.hash_one(&node);
        if let Some(&existing) = self
            .table
            .find(hash, |&id| self.nodes.get(id) == Some(&node))
        {
            return Ok(existing);
        }
        if self.nodes.len() >= self.max_nodes {
            self.overflowed = true;
            return Err(TypeRefusal::capacity_overflow("type arena"));
        }
        let (carriers, full) = compute_node_carriers(self, &node);
        let mut meta = compute_mu_meta(self, &node);
        let queue_unfold = match &node {
            TypeNode::Mu { body, .. } => {
                let contractive = is_contractive_mu(self, *body);
                meta.has_raw_mu |= !contractive;
                meta.free_depth == 0 && contractive
            }
            _ => false,
        };
        let id = self.nodes.try_push(node)?;
        self.carriers.push(carriers);
        self.full_carriers.push(full);
        self.mu_meta.push(meta);
        let nodes = &self.nodes;
        self.table.insert_unique(hash, id, |&existing| {
            nodes.get(existing).map_or(0, |n| FxBuildHasher.hash_one(n))
        });
        if queue_unfold {
            pending_unfold.push(id);
        }
        Ok(id)
    }

    pub(crate) fn intern_raw(&mut self, node: TypeNode) -> TypeId {
        self.try_intern_raw(node).unwrap_or(self.never)
    }

    /// Interns canonical complement `!inner`, returning [`TypeRefusal`] on overflow.
    pub fn try_neg(&mut self, inner: TypeId) -> Result<TypeId, TypeRefusal> {
        if inner == self.never {
            return Ok(self.any);
        }
        if inner == self.any {
            return Ok(self.never);
        }
        if let Some(TypeNode::Neg(double)) = self.get(inner) {
            return Ok(*double);
        }
        self.try_intern_raw(TypeNode::Neg(inner))
    }

    /// Returns the singleton boolean literal type `true` or `false`.
    #[must_use]
    pub const fn bool_lit(&self, value: bool) -> TypeId {
        if value {
            self.bool_true
        } else {
            self.bool_false
        }
    }

    /// Interns a refined [`FloatDomain`] (collapsing empty to `never`).
    pub fn float(&mut self, domain: FloatDomain) -> TypeId {
        if domain.is_empty() {
            return self.never;
        }
        if domain.is_top() {
            return match domain.kind() {
                FloatKind::F16 => self.f16_ty,
                FloatKind::Bf16 => self.bf16_ty,
                FloatKind::F32 => self.f32_ty,
                FloatKind::F64 => self.f64_ty,
            };
        }
        self.intern_raw(TypeNode::Float(domain))
    }

    /// Interns a bare atom singleton `#tag`.
    pub fn atom(&mut self, tag: SymId) -> TypeId {
        self.intern_raw(TypeNode::Atom(tag))
    }

    /// Interns a payload-carrying atom `#tag(payload)` (`never` payload collapses to `never`).
    pub fn atom_payload(&mut self, tag: SymId, payload: TypeId) -> TypeId {
        if payload == self.never {
            self.never
        } else {
            self.intern_raw(TypeNode::AtomPayload { tag, payload })
        }
    }

    /// Interns `#tag(..)` (an atom `#tag` carrying any payload).
    pub fn atom_any_payload(&mut self, tag: SymId) -> TypeId {
        self.intern_raw(TypeNode::AtomPayload {
            tag,
            payload: self.any,
        })
    }

    /// Interns a tuple `(T0, ...)` (0-tuple collapses to `()`, any `never` element collapses to `never`).
    pub fn tuple(&mut self, elems: impl IntoIterator<Item = TypeId>) -> TypeId {
        let items: Box<[TypeId]> = elems.into_iter().collect();
        if items.is_empty() {
            return self.unit;
        }
        if items.contains(&self.never) {
            return self.never;
        }
        self.intern_raw(TypeNode::Tuple(items))
    }

    /// Interns a first-class function type `(P0, ...) -> ret`.
    pub fn func(&mut self, params: impl IntoIterator<Item = TypeId>, ret: TypeId) -> TypeId {
        let params: Box<[TypeId]> = params.into_iter().collect();
        self.intern_raw(TypeNode::Fn { params, ret })
    }

    /// Interns canonical complement `!inner` (`!never = any`, `!any = never`, `!!T = T`).
    pub fn neg(&mut self, inner: TypeId) -> TypeId {
        self.try_neg(inner).unwrap_or(self.never)
    }

    /// Interns a canonical set-theoretic union `A | B | ...` in `O(k log k)`.
    pub fn union(&mut self, members: impl IntoIterator<Item = TypeId>) -> TypeId {
        build_union(self, members.into_iter().collect())
    }

    /// Interns a canonical set-theoretic intersection `A & B & ...` in `O(k log k)`.
    pub fn inter(&mut self, members: impl IntoIterator<Item = TypeId>) -> TypeId {
        build_inter(self, members.into_iter().collect())
    }

    /// Interns a canonical set-theoretic difference `lhs \ rhs`.
    pub fn diff(&mut self, lhs: TypeId, rhs: TypeId) -> TypeId {
        build_diff(self, lhs, rhs)
    }
}
