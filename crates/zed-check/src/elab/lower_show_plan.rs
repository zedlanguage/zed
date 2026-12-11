//! Shared typed lowering plan (`ShowPlan`) for canonical `show(x) -> Utf8String`
//! formatting used identically by [`super::lower_show_zir`] and
//! [`super::lower_show_kernel`] (`R1-07b/lower-expr`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_types::{FloatDomain, TypeArena, TypeId, TypeNode};
use zed_zir::{TypeTestCarrier, TypeTestNode, TypeTestSpec};

use crate::elab::lower_is::build_type_test_spec;

/// Maximum structural nesting depth expanded inline for `show(x)`.
pub(crate) const MAX_SHOW_DEPTH: usize = 12;

/// Canonical typed lowering plan for `show(x)` shared by ZIR and `zed-kernel`.
pub(crate) enum ShowPlan {
    IdentityStr,
    CastToStr,
    CastF32ToStr,
    ConstStr(String),
    AtomPayload {
        tag: SymId,
        name: String,
        payload: TypeId,
    },
    Record(Vec<(SymId, String, TypeId)>),
    Tuple(Vec<TypeId>),
    Array(TypeId),
    Union {
        branches: Vec<(TypeTestSpec, ShowBranch)>,
        fallback: ShowBranch,
    },
    DynamicAny,
}

/// One dispatched arm inside [`ShowPlan::Union`].
pub(crate) enum ShowBranch {
    CastToStr,
    CastF32ToStr,
    Typed(TypeId),
}

fn is_cast_to_str_scalar(arena: &TypeArena, ty: TypeId) -> bool {
    matches!(
        arena.get(ty),
        Some(
            TypeNode::Int(_)
                | TypeNode::Rat
                | TypeNode::Bool
                | TypeNode::BoolLit(_)
                | TypeNode::Utf8String
                | TypeNode::Float(FloatDomain::F64(_) | FloatDomain::F16(_) | FloatDomain::Bf16(_))
        )
    )
}

fn scalar_carrier_of(arena: &TypeArena, ty: TypeId) -> Option<TypeTestCarrier> {
    match arena.get(ty)? {
        TypeNode::Int(_) => Some(TypeTestCarrier::Int),
        TypeNode::Rat => Some(TypeTestCarrier::Rat),
        TypeNode::Bool | TypeNode::BoolLit(_) => Some(TypeTestCarrier::Bool),
        TypeNode::Utf8String => Some(TypeTestCarrier::Utf8String),
        TypeNode::Float(_) => Some(TypeTestCarrier::Float),
        _ => None,
    }
}

/// Builds a canonical [`TypeTestSpec`] matching any primitive accepted by `CastToStr`.
#[must_use]
pub(crate) fn dynamic_scalar_spec() -> TypeTestSpec {
    TypeTestSpec {
        negated: false,
        root: 5,
        nodes: vec![
            TypeTestNode::Carrier(TypeTestCarrier::Int),
            TypeTestNode::Carrier(TypeTestCarrier::Rat),
            TypeTestNode::Carrier(TypeTestCarrier::Float),
            TypeTestNode::Carrier(TypeTestCarrier::Bool),
            TypeTestNode::Carrier(TypeTestCarrier::Utf8String),
            TypeTestNode::Union(vec![0, 1, 2, 3, 4]),
        ],
    }
}

/// Classifies `ty` into a canonical [`ShowPlan`] shared identically by ZIR and kernel lowering.
pub(crate) fn classify_show_plan(
    arena: &TypeArena,
    interner: &Interner,
    ty: Option<TypeId>,
    depth: usize,
) -> ShowPlan {
    if depth >= MAX_SHOW_DEPTH {
        return ShowPlan::DynamicAny;
    }
    let Some(tid) = ty else {
        return ShowPlan::DynamicAny;
    };
    match arena.get(tid) {
        Some(TypeNode::Utf8String) => ShowPlan::IdentityStr,
        Some(TypeNode::Float(FloatDomain::F32(_))) => ShowPlan::CastF32ToStr,
        Some(_) if is_cast_to_str_scalar(arena, tid) => ShowPlan::CastToStr,
        Some(TypeNode::Unit) => ShowPlan::ConstStr("()".to_owned()),
        Some(TypeNode::Atom(sym)) => {
            let name = interner.resolve(*sym).unwrap_or("atom");
            ShowPlan::ConstStr(format!("#{name}"))
        }
        Some(TypeNode::AtomPayload { tag, payload }) => {
            let name = interner.resolve(*tag).unwrap_or("atom").to_owned();
            ShowPlan::AtomPayload {
                tag: *tag,
                name,
                payload: *payload,
            }
        }
        Some(TypeNode::Record(rec)) => {
            if rec.fields.is_empty() {
                if rec.open {
                    ShowPlan::DynamicAny
                } else {
                    ShowPlan::ConstStr("{}".to_owned())
                }
            } else {
                let fields = rec
                    .fields
                    .iter()
                    .map(|f| {
                        let name = interner.resolve(f.name).unwrap_or("_").to_owned();
                        (f.name, name, f.ty)
                    })
                    .collect();
                ShowPlan::Record(fields)
            }
        }
        Some(TypeNode::Tuple(elems)) => {
            if elems.is_empty() {
                ShowPlan::ConstStr("()".to_owned())
            } else {
                ShowPlan::Tuple(elems.to_vec())
            }
        }
        Some(TypeNode::Array { elem, .. }) => ShowPlan::Array(*elem),
        Some(TypeNode::Union(items)) => classify_show_union(arena, items),
        _ => ShowPlan::DynamicAny,
    }
}

fn classify_show_union(arena: &TypeArena, items: &[TypeId]) -> ShowPlan {
    if items.is_empty() {
        return ShowPlan::DynamicAny;
    }
    if items.iter().all(|&m| is_cast_to_str_scalar(arena, m)) {
        return ShowPlan::CastToStr;
    }
    let has_f64 = items.iter().any(|&m| {
        matches!(
            arena.get(m),
            Some(TypeNode::Float(
                FloatDomain::F64(_) | FloatDomain::F16(_) | FloatDomain::Bf16(_)
            ))
        )
    });
    let mut scalar_carriers: Vec<TypeTestCarrier> = Vec::new();
    let mut has_f32_only = false;
    let mut bare_atoms: Vec<TypeId> = Vec::new();
    let mut other_members: Vec<TypeId> = Vec::new();

    for &m in items {
        if matches!(arena.get(m), Some(TypeNode::Float(FloatDomain::F32(_)))) {
            if has_f64 {
                if !scalar_carriers.contains(&TypeTestCarrier::Float) {
                    scalar_carriers.push(TypeTestCarrier::Float);
                }
            } else {
                has_f32_only = true;
            }
        } else if is_cast_to_str_scalar(arena, m) {
            if let Some(c) = scalar_carrier_of(arena, m)
                && !scalar_carriers.contains(&c)
            {
                scalar_carriers.push(c);
            }
        } else if matches!(arena.get(m), Some(TypeNode::Atom(_))) {
            bare_atoms.push(m);
        } else {
            other_members.push(m);
        }
    }

    build_union_plan(
        arena,
        bare_atoms,
        has_f32_only,
        scalar_carriers,
        other_members,
    )
}

fn build_union_plan(
    arena: &TypeArena,
    bare_atoms: Vec<TypeId>,
    has_f32_only: bool,
    scalar_carriers: Vec<TypeTestCarrier>,
    other_members: Vec<TypeId>,
) -> ShowPlan {
    let mut entries: Vec<(Option<TypeTestSpec>, ShowBranch)> = Vec::new();
    for m in bare_atoms {
        entries.push((build_type_test_spec(arena, m, false), ShowBranch::Typed(m)));
    }
    if has_f32_only {
        entries.push((
            Some(TypeTestSpec::carrier(TypeTestCarrier::Float, false)),
            ShowBranch::CastF32ToStr,
        ));
    }
    if !scalar_carriers.is_empty() {
        let spec = if scalar_carriers.len() == 1 {
            TypeTestSpec::carrier(scalar_carriers[0], false)
        } else {
            let n = scalar_carriers.len();
            let mut nodes: Vec<TypeTestNode> = scalar_carriers
                .into_iter()
                .map(TypeTestNode::Carrier)
                .collect();
            nodes.push(TypeTestNode::Union((0..n as u32).collect()));
            TypeTestSpec {
                negated: false,
                root: n as u32,
                nodes,
            }
        };
        entries.push((Some(spec), ShowBranch::CastToStr));
    }
    for m in other_members {
        entries.push((build_type_test_spec(arena, m, false), ShowBranch::Typed(m)));
    }

    let Some((_, fallback)) = entries.pop() else {
        return ShowPlan::DynamicAny;
    };
    let mut branches = Vec::with_capacity(entries.len());
    for (spec_opt, br) in entries {
        let Some(spec) = spec_opt else {
            return ShowPlan::DynamicAny;
        };
        branches.push((spec, br));
    }
    ShowPlan::Union { branches, fallback }
}
