//! Unit tests closing `MAX_ZIR_TYPE_NODES`, `lower_opt_readonly`, and
//! union/intersection domain extraction edges in [`super`].

#![forbid(unsafe_code)]

use zed_domains::IntDomain;
use zed_intern::Interner;
use zed_num::Int;
use zed_types::{ArrayLen, MorphismProps, RecordField, RecordRow, TypeArena, TypeId, TypeNode};
use zed_zir::{DomainSummary, ZirType};

use super::{lower_type_to_edge_fact_dag, TypeFactCache};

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
    // 2^11 = 2048 leaves -> 4095 nodes > MAX_ZIR_TYPE_NODES (2048); depth 10 has 2047 nodes,
    // so wrapping depth 10 in any Unary/Map/Tuple/Record/Union/Fn frame triggers its own cap!
    let big = build_deep_tuple_dag(&mut arena, 10);
    let int_ty = arena.intern(TypeNode::Int(IntDomain::top()));

    let arr_ty = arena.intern(TypeNode::Array {
        elem: big,
        len: ArrayLen::Unknown,
    });
    let set_ty = arena.intern(TypeNode::Set(big));
    let rng_ty = arena.intern(TypeNode::Range {
        elem: big,
        inclusive: false,
    });
    let map_ty = arena.intern(TypeNode::Morphism {
        permission: int_ty,
        val: big,
        props: MorphismProps::default(),
    });
    let tup_ty = arena.tuple([big, int_ty]);
    let rec_ty = arena.intern(TypeNode::Record(RecordRow {
        fields: vec![RecordField { name: f0, ty: big }],
        open: false,
    }));
    let uni_ty = arena.union([big, int_ty]);
    let fn_ty = arena.func([big], int_ty);
    let empty_tup = arena.intern(TypeNode::Tuple(Vec::new()));
    let empty_uni = arena.intern(TypeNode::Union(Vec::new()));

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
        lower_type_to_edge_fact_dag(&arena, TypeId::from_raw(999_999)).ty,
        ZirType::Unknown
    );
}

#[test]
fn domain_extraction_covers_union_inter_diff_empty_and_unknown_arms() {
    let mut arena = TypeArena::new();
    let d1 = arena.intern(TypeNode::Int(IntDomain::closed(Int::from(1), Int::from(5))));
    let d2 = arena.intern(TypeNode::Int(IntDomain::closed(
        Int::from(10),
        Int::from(20),
    )));
    let d3 = arena.intern(TypeNode::Int(IntDomain::closed(
        Int::from(3),
        Int::from(12),
    )));
    let never = arena.intern(TypeNode::Never);
    let any = arena.intern(TypeNode::Any);
    let b = arena.intern(TypeNode::Bool);

    // Union with Unknown -> None; Union with only Empty -> bottom; Union with only NonInt -> None.
    let u_unk = arena.intern(TypeNode::Union(vec![d1, any, d2]));
    let u_emp = arena.intern(TypeNode::Union(vec![never, b]));
    let u_non = arena.intern(TypeNode::Union(vec![b]));
    // Inter with disjoint intervals -> Ok(None) -> bottom, followed by another domain arm.
    let i_disj = arena.intern(TypeNode::Inter(vec![d1, d2, d3]));
    let i_emp = arena.intern(TypeNode::Inter(vec![never, d1]));
    let i_non = arena.intern(TypeNode::Inter(vec![b, any]));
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
