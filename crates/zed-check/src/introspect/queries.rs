//! Introspective `::` vs `.` classification and evaluators for `T::fields`,
//! `T::members`, `T::values`, `T::name`/`f::name`, `T::names`/`x::names`,
//! `f::zir`, and `f::residual` (`design/04-04 §3`, `design/04-06 §8.1`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::Bound;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_types::{
    FacetRegistry, TypeArena, TypeId, TypeNode, format_type, is_finite_type, unfold_head,
};
use zed_zir::{FuncId, RegionId};

use super::constraints::EvalStage;
use super::shape::{FieldDesc, IntrospectMeta, IntrospectShape, read_type_shape};
use super::{E_INTROSPECT_DECL_REQUIRED, E_INTROSPECT_STAGE_VIOLATION, E_INTROSPECT_UNENUMERABLE};

/// Distinguishes runtime `.` field/UFCS access from static `::` fact reads (`design/04-04 §3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MemberAccessKind {
    /// `x.name` — runtime field read or UFCS function call.
    DotFieldOrUfcs,
    /// `x::name` — static fact/structure/level-metadata read (never evaluates `x`).
    DoubleColonFact,
}

/// Three normative categories of `::` reads (`design/04-04 §3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DoubleColonCategory {
    /// Attached or derived declaration/value facts (`::units`, `::precision`, `::associative`, `::timeout`, `::cost`).
    AttachedFact,
    /// Static type, IR, and constraint-store structure (`::shape`, `::fields`, `::members`, `::values`, `::zir`, `::residual`, `::constraints`, etc.).
    StaticStructure,
    /// Collection level metadata (`::domain`, `::card`, `::len`, `::u8`, `::chars`, `::codepoints`, `::nfc`, `::nfd`, `::nfkc`, `::nfkd`).
    CollectionLevelMeta,
}

/// Semantic/stage classification of a `::` read (`design/04-06 §8.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IntrospectStage {
    /// Semantic (fixed by source, allowed in semantic expressions).
    Semantic,
    /// Compile-time stage only (`#hint` ceiling: `f::residual`, `address(x)`, user-domain `::constraints`).
    CompileTimeOnly,
}

/// Operand passed to `f::zir`, `f::residual`, or `f::shape` enforcing the
/// normative declaration restriction (`design/04-06 §8.1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CallableOperand {
    /// Resolved top-level declaration name `f`.
    DeclaredFn {
        /// Resolved ZIR function handle.
        func_id: FuncId,
        /// Function body region.
        body: RegionId,
        /// Declared function name.
        name: String,
    },
    /// Direct literal lambda `((...) -> ...)::zir`.
    LiteralLambda {
        /// Lambda body region.
        body: RegionId,
    },
    /// Declaration reference read through a `Zir` `#reference` node (`Ref`).
    ZirRef {
        /// Referenced top-level function handle.
        func_id: FuncId,
        /// Readable body region.
        body: RegionId,
    },
    /// Local variable bound to a function value — FORBIDDEN by `design/04-06 §8.1`!
    LocalFnValue {
        /// Local variable name for diagnostics.
        var_name: String,
    },
}

/// Enumerated canonical value produced by `T::values` (`design/04-06 §8.1`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EnumValue {
    /// Unit `()`.
    Unit,
    /// Boolean (`false < true`).
    Bool(bool),
    /// Exact integer in ascending order.
    Int(Int),
    /// Bare atom `#name`.
    Atom(String),
    /// Payload-carrying atom `#name(payload)`.
    AtomPayload(String, Box<EnumValue>),
    /// Ordered tuple `(v0, v1, ...)`.
    Tuple(Vec<EnumValue>),
    /// Record `{ f0: v0, ... }` with fields in canonical order.
    Record(Vec<(String, EnumValue)>),
}

/// Classifies a `::name` read into one of the three normative categories
/// (`design/04-04 §3`), or `None` if unknown.
#[must_use]
pub fn classify_double_colon_read(
    attr_name: &str,
    registry: &FacetRegistry,
) -> Option<DoubleColonCategory> {
    match attr_name {
        "shape" | "fields" | "members" | "values" | "name" | "names" | "zir" | "residual"
        | "constraints" | "min" | "max" | "range" | "residue" | "minLen" | "maxLen" => {
            Some(DoubleColonCategory::StaticStructure)
        }
        "domain" | "card" | "len" | "u8" | "chars" | "codepoints" | "nfc" | "nfd" | "nfkc"
        | "nfkd" | "keypath" | "keypaths" | "origin" => {
            Some(DoubleColonCategory::CollectionLevelMeta)
        }
        other => {
            if registry.get_by_name(other).is_some() || registry.lookup_lang_fact(other).is_some() {
                Some(DoubleColonCategory::AttachedFact)
            } else {
                None
            }
        }
    }
}

/// Evaluates `T::fields` returning declaration-order visible fields for a struct
/// or interface (`design/04-06 §8.1`, `design/04-01 §4.2.4`).
pub fn read_type_fields(
    arena: &mut TypeArena,
    interner: &Interner,
    ty: TypeId,
    meta: &IntrospectMeta,
    current_unit: Option<&str>,
    span: Span,
) -> Result<Vec<FieldDesc>, Box<DiagDoc>> {
    match read_type_shape(arena, interner, ty, meta, current_unit) {
        IntrospectShape::Struct { fields, .. } | IntrospectShape::Interface { fields, .. } => {
            Ok(fields)
        }
        _ => Err(Box::new(DiagDoc::error(
            E_INTROSPECT_UNENUMERABLE,
            span,
            format!(
                "`{}::fields` requires a struct or interface type",
                format_type(arena, interner, ty)
            ),
        ))),
    }
}

/// Evaluates `T::members` returning declaration-order union member types (`design/04-06 §8.1`).
pub fn read_type_members(
    arena: &mut TypeArena,
    interner: &Interner,
    ty: TypeId,
    meta: &IntrospectMeta,
    span: Span,
) -> Result<Vec<TypeId>, Box<DiagDoc>> {
    match read_type_shape(arena, interner, ty, meta, None) {
        IntrospectShape::Union { members, .. } => Ok(members),
        _ => Err(Box::new(DiagDoc::error(
            E_INTROSPECT_UNENUMERABLE,
            span,
            format!(
                "`{}::members` requires a union type",
                format_type(arena, interner, ty)
            ),
        ))),
    }
}

/// Evaluates `T::name` / `f::name` returning the declared name (`design/04-06 §8.1`).
#[must_use]
pub fn read_decl_name(meta: &IntrospectMeta, ty: TypeId) -> Option<&str> {
    meta.type_names.get(&ty).map(String::as_str)
}

/// Evaluates `T::names` / `x::names` returning outermost-first level names plus
/// leaf (`"_"` if unnamed) (`design/04-06 §8.1`).
#[must_use]
pub fn read_level_names(arena: &TypeArena, ty: TypeId, meta: &IntrospectMeta) -> Vec<String> {
    if let Some(names) = meta.level_names.get(&ty) {
        return names.clone();
    }
    let mut out = Vec::new();
    let mut cur = ty;
    let mut depth = 0usize;
    while depth < 64 {
        match arena.get(cur) {
            Some(TypeNode::Array { elem, .. } | TypeNode::Morphism { val: elem, .. }) => {
                out.push("_".to_owned());
                cur = *elem;
                depth += 1;
            }
            _ => break,
        }
    }
    out.push(
        meta.type_names
            .get(&cur)
            .cloned()
            .unwrap_or_else(|| "_".to_owned()),
    );
    out
}

/// Enforces the normative declaration restriction on `f::zir`, `f::residual`,
/// and `f::shape` (`design/04-06 §8.1`): accepts resolved declaration names,
/// direct literal lambdas, and ZIR `Ref`s; rejects local function variables!
pub fn validate_callable_introspect_operand(
    operand: &CallableOperand,
    read_name: &str,
    span: Span,
) -> Result<RegionId, Box<DiagDoc>> {
    match operand {
        CallableOperand::DeclaredFn { body, .. }
        | CallableOperand::LiteralLambda { body }
        | CallableOperand::ZirRef { body, .. } => Ok(*body),
        CallableOperand::LocalFnValue { var_name } => Err(Box::new(
            DiagDoc::error(
                E_INTROSPECT_DECL_REQUIRED,
                span,
                format!(
                    "`{var_name}::{read_name}` is forbidden on a local variable bound to a function value"
                ),
            )
            .with_note(
                "pass a resolved declaration name, a direct literal lambda `((...) -> ...)::zir`, or read through a ZIR `Ref`",
            ),
        )),
    }
}

/// Evaluates `f::zir` (semantic stage, returning body `RegionId` + stage classification).
pub fn read_callable_zir(
    operand: &CallableOperand,
    span: Span,
) -> Result<(RegionId, IntrospectStage), Box<DiagDoc>> {
    let body = validate_callable_introspect_operand(operand, "zir", span)?;
    Ok((body, IntrospectStage::Semantic))
}

/// Evaluates `f::residual` (strictly compile-time stage `#hint` ceiling, `design/04-06 §8.1`).
pub fn read_callable_residual(
    operand: &CallableOperand,
    stage: EvalStage,
    span: Span,
) -> Result<(RegionId, IntrospectStage), Box<DiagDoc>> {
    let body = validate_callable_introspect_operand(operand, "residual", span)?;
    if stage == EvalStage::Runtime {
        return Err(Box::new(
            DiagDoc::error(
                E_INTROSPECT_STAGE_VIOLATION,
                span,
                "`::residual` is restricted to compile-time stage (`#hint` ceiling)",
            )
            .with_note("use `::zir` for semantic pre-optimization IR or move `::residual` to compile-time evaluation"),
        ));
    }
    Ok((body, IntrospectStage::CompileTimeOnly))
}

/// Evaluates `T::values` strictly for finite type-enumerable types in `T`'s
/// canonical order (`design/04-06 §8.1`), rejecting unbounded or oversized types
/// deterministically with `E_INTROSPECT_UNENUMERABLE`.
pub fn read_type_values(
    arena: &mut TypeArena,
    interner: &Interner,
    ty: TypeId,
    max_values: usize,
    span: Span,
) -> Result<Vec<EnumValue>, Box<DiagDoc>> {
    let unfolded = unfold_head(arena, ty).unwrap_or(ty);
    if !is_finite_type(arena, unfolded) {
        return Err(Box::new(
            DiagDoc::error(
                E_INTROSPECT_UNENUMERABLE,
                span,
                format!(
                    "`{}::values` cannot enumerate a non-finite or unbounded type",
                    format_type(arena, interner, ty)
                ),
            )
            .with_note("`::values` accepts only finite type-enumerable types (`bool`, bounded integer ranges, finite sets/atoms, and finite compounds)"),
        ));
    }
    let cap = max_values.max(1);
    let mut vals = enum_type_bounded(arena, interner, unfolded, cap, 0, span)?;
    vals.sort();
    vals.dedup();
    Ok(vals)
}

fn enum_type_bounded(
    arena: &mut TypeArena,
    interner: &Interner,
    ty: TypeId,
    cap: usize,
    depth: usize,
    span: Span,
) -> Result<Vec<EnumValue>, Box<DiagDoc>> {
    if depth > 32 {
        return Err(unenumerable_err("enumeration depth exceeded", span));
    }
    let Some(node) = arena.get(ty).cloned() else {
        return Err(unenumerable_err("unknown type id", span));
    };
    match node {
        TypeNode::Never => Ok(Vec::new()),
        TypeNode::Unit => Ok(vec![EnumValue::Unit]),
        TypeNode::Bool => Ok(vec![EnumValue::Bool(false), EnumValue::Bool(true)]),
        TypeNode::BoolLit(b) => Ok(vec![EnumValue::Bool(b)]),
        TypeNode::Atom(sym) => Ok(vec![EnumValue::Atom(
            interner.resolve(sym).unwrap_or("_").to_owned(),
        )]),
        TypeNode::AtomPayload { tag, payload } => {
            let name = interner.resolve(tag).unwrap_or("_").to_owned();
            let sub = enum_type_bounded(arena, interner, payload, cap, depth + 1, span)?;
            Ok(sub
                .into_iter()
                .map(|v| EnumValue::AtomPayload(name.clone(), Box::new(v)))
                .collect())
        }
        TypeNode::Int(dom) => enum_int_domain(&dom, cap, span),
        TypeNode::Union(members) => {
            let mut out = Vec::new();
            for m in members {
                let part = enum_type_bounded(arena, interner, m, cap, depth + 1, span)?;
                if out.len().saturating_add(part.len()) > cap {
                    return Err(unenumerable_err(
                        "union cardinality exceeds enumeration cap",
                        span,
                    ));
                }
                out.extend(part);
            }
            Ok(out)
        }
        TypeNode::Tuple(items) => enum_tuple(arena, interner, &items, cap, depth, span),
        TypeNode::Record(rec) if !rec.open => {
            enum_closed_record(arena, interner, &rec, cap, depth, span)
        }
        _ => Err(unenumerable_err("type is not finite-enumerable", span)),
    }
}

fn enum_int_domain(
    dom: &zed_domains::IntDomain,
    cap: usize,
    span: Span,
) -> Result<Vec<EnumValue>, Box<DiagDoc>> {
    if let Some(fs) = dom.finite_set() {
        if fs.len() > cap {
            return Err(unenumerable_err(
                "integer set exceeds enumeration cap",
                span,
            ));
        }
        return Ok(fs.iter().cloned().map(EnumValue::Int).collect());
    }
    let (Some(Bound::Finite(lo)), Some(Bound::Finite(hi))) =
        (dom.interval().lo(), dom.interval().hi())
    else {
        return Err(unenumerable_err("unbounded integer interval", span));
    };
    let step = if dom.congruence().modulus.is_zero() {
        Int::one()
    } else {
        dom.congruence().modulus.clone()
    };
    let mut out = Vec::new();
    let mut cur = lo.clone();
    while cur <= *hi {
        if out.len() >= cap {
            return Err(unenumerable_err(
                "integer range exceeds enumeration cap",
                span,
            ));
        }
        if dom.congruence().contains(&cur) {
            out.push(EnumValue::Int(cur.clone()));
        }
        cur = cur.add(&step);
    }
    Ok(out)
}

fn enum_tuple(
    arena: &mut TypeArena,
    interner: &Interner,
    items: &[TypeId],
    cap: usize,
    depth: usize,
    span: Span,
) -> Result<Vec<EnumValue>, Box<DiagDoc>> {
    let mut acc: Vec<Vec<EnumValue>> = vec![Vec::new()];
    for &item_ty in items {
        let choices = enum_type_bounded(arena, interner, item_ty, cap, depth + 1, span)?;
        if acc.len().saturating_mul(choices.len()) > cap {
            return Err(unenumerable_err(
                "tuple product exceeds enumeration cap",
                span,
            ));
        }
        let mut next = Vec::with_capacity(acc.len() * choices.len());
        for prefix in &acc {
            for ch in &choices {
                let mut row = prefix.clone();
                row.push(ch.clone());
                next.push(row);
            }
        }
        acc = next;
    }
    Ok(acc.into_iter().map(EnumValue::Tuple).collect())
}

fn enum_closed_record(
    arena: &mut TypeArena,
    interner: &Interner,
    rec: &zed_types::RecordType,
    cap: usize,
    depth: usize,
    span: Span,
) -> Result<Vec<EnumValue>, Box<DiagDoc>> {
    let mut acc: Vec<Vec<(String, EnumValue)>> = vec![Vec::new()];
    for field in &rec.fields {
        let fname = interner.resolve(field.name).unwrap_or("_").to_owned();
        let choices = enum_type_bounded(arena, interner, field.ty, cap, depth + 1, span)?;
        if acc.len().saturating_mul(choices.len()) > cap {
            return Err(unenumerable_err(
                "record product exceeds enumeration cap",
                span,
            ));
        }
        let mut next = Vec::with_capacity(acc.len() * choices.len());
        for prefix in &acc {
            for ch in &choices {
                let mut row = prefix.clone();
                row.push((fname.clone(), ch.clone()));
                next.push(row);
            }
        }
        acc = next;
    }
    Ok(acc.into_iter().map(EnumValue::Record).collect())
}

fn unenumerable_err(detail: &str, span: Span) -> Box<DiagDoc> {
    Box::new(DiagDoc::error(
        E_INTROSPECT_UNENUMERABLE,
        span,
        format!("`::values` failed: {detail}"),
    ))
}
