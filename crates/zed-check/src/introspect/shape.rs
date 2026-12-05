//! Normative 12-constructor `Shape` introspection (`T::shape` / `x::shape`)
//! producing one unfolded layer after set-theoretic normalization
//! (`design/04-06 §8.1`–`§8.2`, `design/04-01 §4.2.4`).

#![forbid(unsafe_code)]

use zed_domains::IntDomain;
use zed_hash::{Digest, FastHashMap};
use zed_intern::{Interner, SymId};
use zed_types::{TypeArena, TypeId, TypeNode, unfold_head};

use super::constraints::{ConstraintsCell, extract_constraints_cell};

/// Parameter passing mode in [`ParamDesc`] (`design/04-06 §8.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ParamKind {
    /// Positional parameter.
    Positional,
    /// Named parameter.
    Named,
}

/// Introspected struct/interface field descriptor (`design/04-06 §8.2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldDesc {
    /// Canonical field key symbol.
    pub key: SymId,
    /// Semantic field name.
    pub name: String,
    /// Field value type.
    pub value_type: TypeId,
    /// Optional content-addressed default ZIR digest (`#none` when absent).
    pub default_digest: Option<Digest>,
    /// Attached facet digests on this field.
    pub facet_digests: Vec<Digest>,
    /// Whether this field was declared `local` in its owning unit (`design/04-01 §4.2.4`).
    pub is_local: bool,
}

/// Introspected function parameter descriptor (`design/04-06 §8.2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParamDesc {
    /// Optional semantic parameter name (`None` for unnamed positional parameters).
    pub name: Option<String>,
    /// Positional or named slot kind.
    pub kind: ParamKind,
    /// Parameter value type.
    pub value_type: TypeId,
    /// Optional content-addressed default ZIR digest.
    pub default_digest: Option<Digest>,
}

/// All 12 normative `Shape` constructors from `design/04-06 §8.2`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IntrospectShape {
    /// `#scalar(name:, constraints:)`
    Scalar {
        /// Canonical scalar type name (`int`, `bool`, `rat`, `f64`, `()`, etc.).
        name: String,
        /// On-demand constraint-store cell.
        constraints: ConstraintsCell,
    },
    /// `#string(name:, syntax:, constraints:)`
    String {
        /// String carrier name (`Utf8String`, `Bytes`).
        name: String,
        /// Optional nominal grammar name (`#none` when unconstrained).
        syntax: Option<String>,
        /// On-demand constraint-store cell (including length bounds).
        constraints: ConstraintsCell,
    },
    /// `#atom(name:, payload:)`
    Atom {
        /// Atom tag name (or `"_"` for universal `#_`).
        name: String,
        /// Optional payload type (`#none` for bare `#tag`).
        payload: Option<TypeId>,
    },
    /// `#struct(name:, fields:, syntax:)`
    Struct {
        /// Optional declared struct name (`None` for anonymous structural records).
        name: Option<String>,
        /// Visible fields in declaration order (`local` fields hidden outside declaring unit).
        fields: Vec<FieldDesc>,
        /// Optional nominal grammar name.
        syntax: Option<String>,
    },
    /// `#interface(name:, fields:)`
    Interface {
        /// Declared interface name.
        name: String,
        /// Interface fields in declaration order.
        fields: Vec<FieldDesc>,
    },
    /// `#tuple(items:)`
    Tuple {
        /// Ordered tuple item types.
        items: Vec<TypeId>,
    },
    /// `#union(name:, members:)`
    Union {
        /// Optional declared union name.
        name: Option<String>,
        /// Union member types in declaration order.
        members: Vec<TypeId>,
    },
    /// `#morphism(guarantee:, permission:, value:)`
    Morphism {
        /// Statically guaranteed key domain `L`.
        guarantee: TypeId,
        /// Statically permitted key domain `U`.
        permission: TypeId,
        /// Value codomain `V`.
        value: TypeId,
    },
    /// `#function(params:, result:)`
    Function {
        /// Ordered function parameter descriptors.
        params: Vec<ParamDesc>,
        /// Return type.
        result: TypeId,
    },
    /// `#refined(base:, predicate:)`
    Refined {
        /// Underlying base type.
        base: TypeId,
        /// Canonical alpha-normalized predicate ZIR digest.
        predicate_digest: Digest,
    },
    /// `#negation(of:)`
    Negation {
        /// Complemented inner type.
        of: TypeId,
    },
    /// `#intersection(parts:)`
    Intersection {
        /// Intersected component types.
        parts: Vec<TypeId>,
    },
}

/// Optional declaration-level metadata side-table supplying names, declaration
/// ordering, `local` visibility, nominal grammars, interface markers, level
/// names, and opaque `where` predicate digests for compile-time introspection.
#[derive(Clone, Debug, Default)]
pub struct IntrospectMeta {
    /// Declared name for a named type (`T::name`).
    pub type_names: FastHashMap<TypeId, String>,
    /// Unit name owning a declared struct/type (used to enforce `local` field hiding).
    pub declaring_units: FastHashMap<TypeId, String>,
    /// Declaration-order fields for named structs and interfaces.
    pub declared_fields: FastHashMap<TypeId, Vec<FieldDesc>>,
    /// Types explicitly declared as `interface` (rather than `struct`).
    pub interface_types: FastHashMap<TypeId, String>,
    /// Declaration-order union members for named unions.
    pub declared_union_members: FastHashMap<TypeId, Vec<TypeId>>,
    /// Nominal grammar syntax name attached to a string or struct type.
    pub grammars: FastHashMap<TypeId, String>,
    /// Level names for `T::names` / `x::names` (outermost first; leaf `"_"` appended when unnamed).
    pub level_names: FastHashMap<TypeId, Vec<String>>,
    /// Optional function parameter metadata overrides.
    pub fn_params: FastHashMap<TypeId, Vec<ParamDesc>>,
    /// Optional length refinement carried for `Utf8String` / `Bytes`.
    pub length_domains: FastHashMap<TypeId, IntDomain>,
    /// Opaque `where` refinement attachment `(base_ty, predicate_digest)` keyed by wrapper `TypeId`.
    pub refined_predicates: FastHashMap<TypeId, (TypeId, Digest)>,
}

/// Evaluates `T::shape` / `x::shape` returning one unfolded [`IntrospectShape`]
/// layer after set-theoretic normalization (`design/04-06 §8.1`–`§8.2`).
#[must_use]
pub fn read_type_shape(
    arena: &mut TypeArena,
    interner: &Interner,
    ty: TypeId,
    meta: &IntrospectMeta,
    current_unit: Option<&str>,
) -> IntrospectShape {
    if let Some(&(base, predicate_digest)) = meta.refined_predicates.get(&ty) {
        return IntrospectShape::Refined {
            base,
            predicate_digest,
        };
    }
    let unfolded = unfold_head(arena, ty).unwrap_or(ty);
    let len_dom = meta
        .length_domains
        .get(&ty)
        .or_else(|| meta.length_domains.get(&unfolded));
    let constraints = extract_constraints_cell(arena, unfolded, len_dom);
    let Some(node) = arena.get(unfolded).cloned() else {
        return IntrospectShape::Scalar {
            name: "_".to_owned(),
            constraints,
        };
    };
    if let Some(scalar_or_str) =
        shape_from_leaf_node(&node, ty, constraints.clone(), interner, meta, arena.any)
    {
        return scalar_or_str;
    }
    shape_from_compound_node(arena, interner, ty, &node, constraints, meta, current_unit)
}

fn shape_from_leaf_node(
    node: &TypeNode,
    ty: TypeId,
    constraints: ConstraintsCell,
    interner: &Interner,
    meta: &IntrospectMeta,
    any_ty: TypeId,
) -> Option<IntrospectShape> {
    let scalar = |name: &str| IntrospectShape::Scalar {
        name: name.to_owned(),
        constraints: constraints.clone(),
    };
    match node {
        TypeNode::Never => Some(scalar("never")),
        TypeNode::Any => Some(scalar("_")),
        TypeNode::Unit => Some(scalar("()")),
        TypeNode::Bool | TypeNode::BoolLit(_) => Some(scalar("bool")),
        TypeNode::Int(_) => Some(scalar("int")),
        TypeNode::Rat => Some(scalar("rat")),
        TypeNode::Float(fd) => Some(scalar(fd.kind().name())),
        TypeNode::Utf8String => Some(IntrospectShape::String {
            name: "Utf8String".to_owned(),
            syntax: meta.grammars.get(&ty).cloned(),
            constraints,
        }),
        TypeNode::Bytes => Some(IntrospectShape::String {
            name: "Bytes".to_owned(),
            syntax: meta.grammars.get(&ty).cloned(),
            constraints,
        }),
        TypeNode::AnyAtom => Some(IntrospectShape::Atom {
            name: "_".to_owned(),
            payload: Some(any_ty),
        }),
        TypeNode::Atom(sym) => Some(IntrospectShape::Atom {
            name: interner.resolve(*sym).unwrap_or("_").to_owned(),
            payload: None,
        }),
        TypeNode::AtomPayload { tag, payload } => Some(IntrospectShape::Atom {
            name: interner.resolve(*tag).unwrap_or("_").to_owned(),
            payload: Some(*payload),
        }),
        _ => None,
    }
}

fn shape_from_compound_node(
    arena: &mut TypeArena,
    interner: &Interner,
    ty: TypeId,
    node: &TypeNode,
    constraints: ConstraintsCell,
    meta: &IntrospectMeta,
    current_unit: Option<&str>,
) -> IntrospectShape {
    match node {
        TypeNode::Tuple(items) => IntrospectShape::Tuple {
            items: items.to_vec(),
        },
        TypeNode::Record(rec) => {
            build_record_or_interface_shape(ty, rec, interner, meta, current_unit)
        }
        TypeNode::Union(members) => IntrospectShape::Union {
            name: meta.type_names.get(&ty).cloned(),
            members: meta
                .declared_union_members
                .get(&ty)
                .cloned()
                .unwrap_or_else(|| members.to_vec()),
        },
        TypeNode::Inter(parts) => IntrospectShape::Intersection {
            parts: parts.to_vec(),
        },
        TypeNode::Neg(inner) => IntrospectShape::Negation { of: *inner },
        TypeNode::Diff(lhs, rhs) => {
            let neg_rhs = arena.neg(*rhs);
            IntrospectShape::Intersection {
                parts: vec![*lhs, neg_rhs],
            }
        }
        TypeNode::Fn { params, ret } => build_fn_shape(ty, params, *ret, meta),
        _ => shape_from_morphism_or_fallback(arena, node, constraints),
    }
}

fn build_fn_shape(
    ty: TypeId,
    params: &[TypeId],
    ret: TypeId,
    meta: &IntrospectMeta,
) -> IntrospectShape {
    let param_descs = meta.fn_params.get(&ty).cloned().unwrap_or_else(|| {
        params
            .iter()
            .map(|&value_type| ParamDesc {
                name: None,
                kind: ParamKind::Positional,
                value_type,
                default_digest: None,
            })
            .collect()
    });
    IntrospectShape::Function {
        params: param_descs,
        result: ret,
    }
}

fn shape_from_morphism_or_fallback(
    arena: &mut TypeArena,
    node: &TypeNode,
    constraints: ConstraintsCell,
) -> IntrospectShape {
    match node {
        TypeNode::Morphism {
            guarantee,
            permission,
            val,
            ..
        } => IntrospectShape::Morphism {
            guarantee: *guarantee,
            permission: *permission,
            value: *val,
        },
        TypeNode::Array { elem, .. } => {
            let idx_ty = arena.int_interval(zed_domains::Interval::at_least(zed_num::Int::zero()));
            IntrospectShape::Morphism {
                guarantee: idx_ty,
                permission: idx_ty,
                value: *elem,
            }
        }
        TypeNode::Set(elem) => IntrospectShape::Morphism {
            guarantee: arena.never,
            permission: *elem,
            value: *elem,
        },
        TypeNode::Range { elem, .. } => IntrospectShape::Morphism {
            guarantee: *elem,
            permission: *elem,
            value: *elem,
        },
        _ => IntrospectShape::Scalar {
            name: "_".to_owned(),
            constraints,
        },
    }
}

fn build_record_or_interface_shape(
    ty: TypeId,
    rec: &zed_types::RecordType,
    interner: &Interner,
    meta: &IntrospectMeta,
    current_unit: Option<&str>,
) -> IntrospectShape {
    let same_unit = match (meta.declaring_units.get(&ty), current_unit) {
        (Some(owner), Some(cur)) => owner == cur,
        (Some(_), None) => false,
        (None, _) => true,
    };
    let fields: Vec<FieldDesc> = if let Some(declared) = meta.declared_fields.get(&ty) {
        declared
            .iter()
            .filter(|f| !f.is_local || same_unit)
            .cloned()
            .collect()
    } else {
        rec.fields
            .iter()
            .map(|f| FieldDesc {
                key: f.name,
                name: interner.resolve(f.name).unwrap_or("_").to_owned(),
                value_type: f.ty,
                default_digest: None,
                facet_digests: Vec::new(),
                is_local: false,
            })
            .collect()
    };
    if let Some(iface_name) = meta.interface_types.get(&ty) {
        IntrospectShape::Interface {
            name: iface_name.clone(),
            fields,
        }
    } else {
        IntrospectShape::Struct {
            name: meta.type_names.get(&ty).cloned(),
            fields,
            syntax: meta.grammars.get(&ty).cloned(),
        }
    }
}
