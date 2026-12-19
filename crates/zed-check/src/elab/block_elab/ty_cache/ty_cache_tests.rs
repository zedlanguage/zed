//! Unit tests closing `MAX_ZIR_TYPE_NODES`, `lower_opt_readonly`, and
//! union/intersection domain extraction edges in [`super`].

#![forbid(unsafe_code)]

use zed_domains::IntDomain;
use zed_intern::Interner;
use zed_num::Int;
use zed_types::{RecordField, RecordType, TypeArena, TypeId, TypeNode};
use zed_zir::{DomainSummary, ZirType};

use super::{TypeFactCache, lower_type_to_edge_fact_dag};

fn build_deep_tuple_dag(arena: &mut TypeArena, depth: usize) -> TypeId {
    let mut cur = arena.intern(TypeNode::Int(IntDomain::top()));
    for _ in 0..depth {
        cur = arena.tuple([cur, cur]);
    }
    cur
}

#[test]
fn type_node_cap_collapses_all_compound_frames_to_unknown() {
    let mut interner = Interner::new();
    let f0 = interner.intern("f0");
    let mut arena = TypeArena::new();
    // Depth 10 has 2047 nodes; wrapping it in one Array makes `big` exactly 2048 nodes
    // (MAX_ZIR_TYPE_NODES), so wrapping `big` in any Unary/Map/Tuple/Record/Union/Fn
    // frame pushes total >= 2049 > 2048 and triggers that frame's cap branch.
    let d10 = build_deep_tuple_dag(&mut arena, 10);
    let big = arena.intern(TypeNode::Array {
        elem: d10,
        len: None,
    });
    let int_ty = arena.intern(TypeNode::Int(IntDomain::top()));

    let arr_ty = arena.intern(TypeNode::Array {
        elem: big,
        len: None,
    });
    let set_ty = arena.intern(TypeNode::Set(big));
    let rng_ty = arena.intern(TypeNode::Range {
        elem: big,
        finite: true,
    });
    let map_ty = arena.intern(TypeNode::Morphism {
        guarantee: int_ty,
        permission: int_ty,
        val: big,
        finite: true,
    });
    let tup_ty = arena.tuple([big, int_ty]);
    let rec_ty = arena.intern(TypeNode::Record(RecordType {
        fields: vec![RecordField { name: f0, ty: big }].into(),
        open: false,
    }));
    let uni_ty = arena.union([big, int_ty]);
    let fn_ty = arena.func([big], int_ty);
    let empty_tup = arena.intern(TypeNode::Tuple(Vec::new().into()));
    let empty_uni = arena.intern(TypeNode::Union(Vec::new().into()));

    let mut cache = TypeFactCache::new();
    for ty in [
        arr_ty, set_ty, rng_ty, map_ty, tup_ty, rec_ty, uni_ty, fn_ty,
    ] {
        let fact = cache.lower_fact(&arena, ty);
        assert_eq!(fact.ty, ZirType::Unknown);
    }
    assert_eq!(cache.lower_fact(&arena, empty_tup).ty, ZirType::Unit);
    assert_eq!(cache.lower_fact(&arena, empty_uni).ty, ZirType::Unit);
    assert_eq!(cache.lower_opt(&arena, None).ty, ZirType::Unknown);
    assert_eq!(cache.lower_opt_readonly(&arena, None).ty, ZirType::Unknown);
    assert_eq!(
        cache.lower_opt_readonly(&arena, Some(arr_ty)).ty,
        ZirType::Unknown
    );
    let fresh_bool = arena.intern(TypeNode::Bool);
    assert_eq!(
        cache.lower_opt_readonly(&arena, Some(fresh_bool)).ty,
        ZirType::Bool
    );
    assert_eq!(
        lower_type_to_edge_fact_dag(&arena, TypeId(999_999)).ty,
        ZirType::Unknown
    );
    // Cover normal (non-overflow) lowering of every leaf and compound frame kind.
    let small_bm = arena.intern(TypeNode::BiMap {
        key: int_ty,
        val: fresh_bool,
        total: true,
    });
    let small_atom = arena.intern(TypeNode::Atom(f0));
    let bm_or_atom = arena.union([small_bm, small_atom]);
    assert!(cache.lower_fact(&arena, small_bm).needs_rc());
    assert!(cache.lower_fact(&arena, bm_or_atom).needs_rc());
    let small_tys = [
        arena.intern(TypeNode::Unit),
        arena.intern(TypeNode::Rat),
        arena.intern(TypeNode::Utf8String),
        arena.intern(TypeNode::Bytes),
        arena.intern(TypeNode::AnyAtom),
        small_atom,
        arena.intern(TypeNode::Float(zed_types::FloatDomain::top(
            zed_types::FloatKind::F64,
        ))),
        arena.intern(TypeNode::Float(zed_types::FloatDomain::top(
            zed_types::FloatKind::F32,
        ))),
        arena.intern(TypeNode::Array {
            elem: int_ty,
            len: None,
        }),
        arena.intern(TypeNode::Set(int_ty)),
        arena.intern(TypeNode::Range {
            elem: int_ty,
            finite: true,
        }),
        arena.intern(TypeNode::Morphism {
            guarantee: int_ty,
            permission: int_ty,
            val: fresh_bool,
            finite: true,
        }),
        small_bm,
        bm_or_atom,
        arena.intern(TypeNode::Record(RecordType {
            fields: vec![RecordField {
                name: f0,
                ty: int_ty,
            }]
            .into(),
            open: false,
        })),
        arena.union([int_ty, fresh_bool]),
        arena.union([int_ty]),
        arena.func([int_ty], fresh_bool),
        arena.intern(TypeNode::Inter(vec![int_ty, fresh_bool].into())),
        arena.intern(TypeNode::Diff(int_ty, fresh_bool)),
    ];
    for ty in small_tys {
        let _ = cache.lower_fact(&arena, ty);
        let _ = cache.lower_fact(&arena, ty);
    }
}

#[test]
fn domain_extraction_covers_union_inter_diff_empty_and_unknown_arms() {
    let mut arena = TypeArena::new();
    let d1 = arena.intern(TypeNode::Int(IntDomain::singleton(Int::from(1))));
    let d2 = arena.intern(TypeNode::Int(IntDomain::singleton(Int::from(10))));
    let d3 = arena.intern(TypeNode::Int(IntDomain::singleton(Int::from(3))));
    let never = arena.intern(TypeNode::Never);
    let any = arena.intern(TypeNode::Any);
    let b = arena.intern(TypeNode::Bool);

    // Union with Unknown -> None; Union with only Empty -> bottom; Union with only NonInt -> None.
    let u_unk = arena.intern(TypeNode::Union(vec![d1, any, d2].into()));
    let u_emp = arena.intern(TypeNode::Union(vec![never, b].into()));
    let u_non = arena.intern(TypeNode::Union(vec![b].into()));
    // Inter with disjoint intervals -> Ok(None) -> bottom, followed by another domain arm.
    let i_disj = arena.intern(TypeNode::Inter(vec![d1, d2, d3].into()));
    let i_emp = arena.intern(TypeNode::Inter(vec![never, d1].into()));
    let i_non = arena.intern(TypeNode::Inter(vec![b, any].into()));
    let diff_ty = arena.intern(TypeNode::Diff(d1, b));

    let mut cache = TypeFactCache::new();
    assert!(cache.lower_fact(&arena, u_unk).domain.is_none());
    assert_eq!(
        cache.lower_fact(&arena, u_emp).domain,
        Some(DomainSummary::bottom())
    );
    assert!(cache.lower_fact(&arena, u_non).domain.is_none());
    assert_eq!(
        cache.lower_fact(&arena, i_disj).domain,
        Some(DomainSummary::bottom())
    );
    assert_eq!(
        cache.lower_fact(&arena, i_emp).domain,
        Some(DomainSummary::bottom())
    );
    assert!(cache.lower_fact(&arena, i_non).domain.is_none());
    assert!(cache.lower_fact(&arena, diff_ty).domain.is_some());
}
