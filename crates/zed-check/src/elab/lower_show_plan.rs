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

#[cfg(test)]
mod tests {
    use super::*;
    use zed_types::RecordType;

    #[test]
    fn scalar_carrier_and_const_show_plans() {
        let mut arena = TypeArena::new();
        let mut interner = Interner::new();
        let a_sym = interner.intern("ok");
        assert_eq!(
            scalar_carrier_of(&arena, arena.bool_ty),
            Some(TypeTestCarrier::Bool)
        );
        assert_eq!(
            scalar_carrier_of(&arena, arena.rat_ty),
            Some(TypeTestCarrier::Rat)
        );
        assert_eq!(scalar_carrier_of(&arena, arena.unit), None);
        let closed_rec = arena.intern(TypeNode::Record(RecordType {
            fields: Box::new([]),
            open: false,
        }));
        let open_rec = arena.intern(TypeNode::Record(RecordType {
            fields: Box::new([]),
            open: true,
        }));
        let atom_ty = arena.atom(a_sym);
        assert!(matches!(
            classify_show_plan(&arena, &interner, None, 0),
            ShowPlan::DynamicAny
        ));
        assert!(matches!(
            classify_show_plan(&arena, &interner, Some(arena.unit), MAX_SHOW_DEPTH),
            ShowPlan::DynamicAny
        ));
        assert!(matches!(
            classify_show_plan(&arena, &interner, Some(arena.unit), 0),
            ShowPlan::ConstStr(_)
        ));
        assert!(matches!(
            classify_show_plan(&arena, &interner, Some(closed_rec), 0),
            ShowPlan::ConstStr(_)
        ));
        assert!(matches!(
            classify_show_plan(&arena, &interner, Some(open_rec), 0),
            ShowPlan::DynamicAny
        ));
        let u1 = arena.union([arena.f32_ty, arena.f64_ty, atom_ty, arena.rat_ty]);
        assert!(matches!(
            classify_show_plan(&arena, &interner, Some(u1), 0),
            ShowPlan::Union { .. }
        ));
        let u2 = arena.union([arena.f32_ty, atom_ty, closed_rec]);
        assert!(matches!(
            classify_show_plan(&arena, &interner, Some(u2), 0),
            ShowPlan::Union { .. }
        ));
        let u_empty = arena.intern(TypeNode::Union(Box::new([])));
        assert!(matches!(
            classify_show_plan(&arena, &interner, Some(u_empty), 0),
            ShowPlan::DynamicAny
        ));
    }

    fn check_and_lower_both(src: &str) {
        let mut interner = zed_intern::Interner::new();
        let (parsed, resolved, typed, _) =
            crate::elaborate_module_source(zed_span::FileId(0), src, &mut interner).expect("elab");
        let _ = crate::elab::lower_unit_to_kernel(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        );
    }

    #[test]
    fn batch2_coll_corpus_reduce_mut_places_and_for_theta_break() {
        let src = r#"
struct BoxV { v: int }
int.bump_pair(d: int) -> (int, int) = (this + d, this);

coll_corpus_ops(xs: [int], m: Map(int, int), s: Set(int), s2: Set(int), bs: Bytes) -> int {
    p1 = xs.pop() else #empty -> (xs, 0);
    sl = xs.slice(0, 1);
    ks = m.keys();
    vs = m.values();
    si = s.insert(1);
    sr = si.remove(1);
    sint = s.inter(s2);
    sdiff = s.diff(s2);
    bg = bs.get(0) else #outOfBounds -> 0;
    bsl = bs.slice(0, 1);
    p1[1] + sl.len + ks.len + vs.len + sr.len + sint.len + sdiff.len + bg + bsl.len
}

map_bool_reduce_and_empty(mb: Map(int, bool)) -> (bool, bool, int) = (
    mb >< (&&) else #empty -> true,
    mb >< (||) else #empty -> false,
    (Set() >< (+)) else #empty -> 0
);

loop_field_and_map_mut(p: BoxV, m0: Map(int, int)) -> int {
    r1 = loop i {
        initial b = p;
        while i < 2;
        got = b.v*.bump_pair(1);
        b.v + got
    };
    r2 = loop i {
        initial m = m0;
        while i < 2;
        _ = (m[0]*.bump_pair(1)) else #notFound -> 0;
        0
    };
    r1 + r2
}

for_frames_with_break(xs: [int]) -> int {
    w = for x in xs {
        if x < 0 { break; };
        x + 1
    };
    w.len
}
"#;
        check_and_lower_both(src);
    }

    #[test]
    fn batch2_closure_interp_prop_def_push_and_branch_subexpr() {
        let src = r#"
closure_interp_and_prop_default(base: int, tag: Utf8String) -> Utf8String {
    def_prop(self: int, d: int = base) -> int = self + d;
    f = (k: int) -> {
        n = k.def_prop();
        "${tag}-${n}"
    };
    f(5)
}

block_bare_push_decl(msg: Utf8String) -> int {
    x = 1;
    stdout <- msg;
    y = x + 1;
    y
}

loop_branch_bind_then_subexpr(flag: bool, flag2: bool) -> int = loop i {
    initial a = 0;
    initial b = 0;
    if flag {
        t = if flag2 {
            a' = a + 1;
            10
        } else {
            a' = a + 2;
            20
        };
        b' = b + t;
    } else {
        a' = a + 3;
        b' = b + 3;
    };
    if i >= 2 { break; };
    a' + b'
};

record_and_call_puns(x: int, y: int) -> int {
    mk(x: int, y: int) -> { x: int, y: int } = { x:, y: };
    r = mk(x:, y:);
    r.x + r.y
}
"#;
        check_and_lower_both(src);
    }
}
