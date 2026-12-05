//! Structural record types, open/closed width subtyping, set-theoretic
//! union/intersection/difference, iterative field/with algebra, and
//! allocation-order-independent `TyDoc` printing tests (`R2-01` `struct-ty`).

use zed_domains::Interval;
use zed_intern::Interner;
use zed_types::{
    Carrier, SubtypeChecker, TypeArena, format_type, is_disjoint, is_empty, is_equiv, is_subtype,
    record_field_type, record_fields, record_with_field,
};

#[test]
fn canonical_record_sorting_dedup_and_never_collapse() {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let y = interner.intern("y");

    let mut arena = TypeArena::new();
    let r1 = arena.record([(y, arena.bool_ty), (x, arena.int_ty)]);
    let r2 = arena.record([(x, arena.int_ty), (y, arena.bool_ty)]);
    assert_eq!(r1, r2, "field order must canonicalize identically");

    // Duplicate fields intersect cleanly.
    let lo = arena.int_interval(Interval::from_i64(0, 10));
    let hi = arena.int_interval(Interval::from_i64(5, 20));
    let mid = arena.int_interval(Interval::from_i64(5, 10));
    let dup = arena.record([(x, lo), (x, hi), (y, arena.bool_ty)]);
    let expected = arena.record([(x, mid), (y, arena.bool_ty)]);
    assert_eq!(dup, expected);

    // Disjoint duplicate fields or `never` field collapse entire record to `never`.
    let disj = arena.record([(x, arena.int_ty), (x, arena.bool_ty)]);
    assert_eq!(disj, arena.never);
    let nev = arena.record([(x, arena.never), (y, arena.int_ty)]);
    assert_eq!(nev, arena.never);
    let nev_closed = arena.closed_record([(x, arena.never)]);
    assert_eq!(nev_closed, arena.never);

    // Empty open record is `any_struct`; empty closed record is distinct and smaller.
    let empty_open = arena.record([]);
    let empty_closed = arena.closed_record([]);
    assert_eq!(empty_open, arena.any_struct);
    assert_ne!(empty_closed, arena.any_struct);
    assert!(is_subtype(&arena, empty_closed, empty_open).unwrap());
    assert!(!is_subtype(&arena, empty_open, empty_closed).unwrap());
    assert!(arena.carriers(r1).contains(Carrier::Struct));
}

#[test]
fn open_and_closed_width_and_depth_subtyping_laws() {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let y = interner.intern("y");
    let z = interner.intern("z");

    let mut arena = TypeArena::new();
    let r0_5 = arena.int_interval(Interval::from_i64(0, 5));
    let r0_10 = arena.int_interval(Interval::from_i64(0, 10));

    let p_open = arena.record([(x, arena.int_ty), (y, arena.int_ty)]);
    let p_wide = arena.record([(x, arena.int_ty)]);
    let p_narrow = arena.record([(x, r0_5), (y, r0_5), (z, arena.bool_ty)]);
    let p_mid = arena.record([(x, r0_10), (y, arena.int_ty)]);
    let p_closed = arena.closed_record([(x, arena.int_ty), (y, arena.int_ty)]);
    let p_closed_x = arena.closed_record([(x, arena.int_ty)]);

    // Width + depth covariance on open records.
    assert!(is_subtype(&arena, p_narrow, p_mid).unwrap());
    assert!(is_subtype(&arena, p_mid, p_open).unwrap());
    assert!(is_subtype(&arena, p_open, p_wide).unwrap());
    assert!(is_subtype(&arena, p_wide, arena.any_struct).unwrap());
    assert!(is_subtype(&arena, arena.any_struct, arena.any).unwrap());

    // Strictness (reverse fails).
    assert!(!is_subtype(&arena, p_wide, p_open).unwrap());
    assert!(!is_subtype(&arena, p_open, p_mid).unwrap());
    assert!(!is_subtype(&arena, arena.any_struct, p_wide).unwrap());

    // Open vs closed width rules.
    assert!(is_subtype(&arena, p_closed, p_open).unwrap());
    assert!(is_subtype(&arena, p_closed, p_wide).unwrap());
    assert!(!is_subtype(&arena, p_open, p_closed).unwrap());
    assert!(!is_subtype(&arena, p_closed, p_closed_x).unwrap());
    assert!(!is_subtype(&arena, p_closed_x, p_closed).unwrap());

    // Disjoint carriers.
    let ry_bool = arena.record([(y, arena.bool_ty)]);
    assert!(is_disjoint(&arena, p_open, arena.int_ty).unwrap());
    assert!(is_disjoint(&arena, p_closed, p_closed_x).unwrap());
    assert!(!is_disjoint(&arena, p_wide, ry_bool).unwrap());

    // Algebraic grid: reflexivity, transitivity, antisymmetry.
    let grid = [
        arena.never,
        p_narrow,
        p_mid,
        p_open,
        p_wide,
        p_closed,
        p_closed_x,
        arena.any_struct,
        arena.any,
    ];
    let mut checker = SubtypeChecker::new(&arena);
    for &a in &grid {
        assert!(checker.is_subtype(a, a).unwrap());
        for &b in &grid {
            let ab = checker.is_subtype(a, b).unwrap();
            let ba = checker.is_subtype(b, a).unwrap();
            assert_eq!(checker.is_equiv(a, b).unwrap(), ab && ba);
            for &c in &grid {
                if ab && checker.is_subtype(b, c).unwrap() {
                    assert!(checker.is_subtype(a, c).unwrap());
                }
            }
        }
    }
}

#[test]
fn set_theoretic_record_union_intersection_and_exact_coverage() {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let y = interner.intern("y");
    let z = interner.intern("z");

    let mut arena = TypeArena::new();
    let rx_int = arena.record([(x, arena.int_ty)]);
    let ry_bool = arena.record([(y, arena.bool_ty)]);
    let rxy = arena.record([(x, arena.int_ty), (y, arena.bool_ty)]);

    // Open & Open merges fields cleanly.
    let inter_xy = arena.inter([rx_int, ry_bool]);
    assert!(is_equiv(&arena, inter_xy, rxy).unwrap());

    // Open & Closed intersects shared fields and rejects extra required open fields.
    let closed_xy = arena.closed_record([(x, arena.int_ty), (y, arena.bool_ty)]);
    let closed_x = arena.closed_record([(x, arena.int_ty)]);
    let r_z = arena.record([(z, arena.str_ty)]);
    assert_eq!(arena.inter([rx_int, closed_xy]), closed_xy);
    assert_eq!(arena.inter([closed_xy, rx_int]), closed_xy);
    assert_eq!(arena.inter([r_z, closed_xy]), arena.never);
    assert_eq!(arena.inter([closed_x, closed_xy]), arena.never);
    assert_eq!(arena.inter([closed_xy, closed_x]), arena.never);

    // Union absorption by `any_struct`.
    assert_eq!(arena.union([rx_int, arena.any_struct]), arena.any_struct);

    // Exact boolean splitting inside record fields: `{ x: bool } == { x: true } | { x: false }`.
    let r_bool = arena.record([(x, arena.bool_ty), (y, arena.int_ty)]);
    let r_true = arena.record([(x, arena.bool_true), (y, arena.int_ty)]);
    let r_false = arena.record([(x, arena.bool_false), (y, arena.int_ty)]);
    let r_split = arena.union([r_true, r_false]);
    assert!(is_equiv(&arena, r_bool, r_split).unwrap());
    let diff = arena.diff(r_bool, r_split);
    assert!(is_empty(&arena, diff).unwrap());

    // Exact Open-Record Reduction Theorem:
    // Closed negatives cannot cover an open positive; open negatives requiring
    // extra unmentioned fields cannot cover an open positive.
    let closed_t = arena.closed_record([(x, arena.bool_true)]);
    let closed_f = arena.closed_record([(x, arena.bool_false)]);
    let closed_tf = arena.union([closed_t, closed_f]);
    let r_bx = arena.record([(x, arena.bool_ty)]);
    assert!(!is_subtype(&arena, r_bx, closed_tf).unwrap());
    assert!(!is_subtype(&arena, r_bx, r_split).unwrap());

    // Closed positive CAN be covered by union of closed negatives (and open negatives).
    let closed_bx = arena.closed_record([(x, arena.bool_ty)]);
    assert!(is_subtype(&arena, closed_bx, closed_tf).unwrap());
    let open_t = arena.record([(x, arena.bool_true)]);
    let open_f = arena.record([(x, arena.bool_false)]);
    let open_tf = arena.union([open_t, open_f]);
    assert!(is_subtype(&arena, closed_bx, open_tf).unwrap());
}

#[test]
fn iterative_record_projection_with_update_and_field_listing() {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let y = interner.intern("y");
    let z = interner.intern("z");

    let mut arena = TypeArena::new();
    let one = arena.int_singleton(1.into());
    let two = arena.int_singleton(2.into());
    let str_ty = arena.str_ty;
    let int_ty = arena.int_ty;
    let f64_ty = arena.f64_ty;
    let bool_ty = arena.bool_ty;
    let bool_true = arena.bool_true;

    let r1 = arena.record([(x, one), (y, bool_true)]);
    let r2 = arena.record([(x, two), (z, str_ty)]);
    let u = arena.union([r1, r2]);

    // Projection on single record and union of records.
    assert_eq!(record_field_type(&mut arena, r1, x), Some(one));
    assert_eq!(record_field_type(&mut arena, r1, z), None);
    let expected_ux = arena.union([one, two]);
    assert_eq!(record_field_type(&mut arena, u, x), Some(expected_ux));
    assert_eq!(record_field_type(&mut arena, u, y), None);

    // `record_with_field` preserves unmodified fields and open/closed status.
    let updated = record_with_field(&mut arena, r1, x, str_ty).unwrap();
    assert_eq!(updated, arena.record([(x, str_ty), (y, bool_true)]));
    assert_eq!(record_with_field(&mut arena, r1, z, int_ty), None);

    let closed = arena.closed_record([(x, int_ty), (y, bool_ty)]);
    let updated_closed = record_with_field(&mut arena, closed, x, str_ty).unwrap();
    assert_eq!(
        updated_closed,
        arena.closed_record([(x, str_ty), (y, bool_ty)])
    );

    // Union update updates every arm preserving arm-specific fields.
    let u_updated = record_with_field(&mut arena, u, x, f64_ty).unwrap();
    let eu1 = arena.record([(x, f64_ty), (y, bool_true)]);
    let eu2 = arena.record([(x, f64_ty), (z, str_ty)]);
    let exp_u = arena.union([eu1, eu2]);
    assert!(is_equiv(&arena, u_updated, exp_u).unwrap());

    // Common field listing across union and intersection.
    let u_fields = record_fields(&mut arena, u).unwrap();
    assert_eq!(u_fields.len(), 1);
    assert_eq!(u_fields[0].name, x);
    assert_eq!(u_fields[0].ty, expected_ux);
    assert_eq!(record_fields(&mut arena, int_ty), None);

    // Diff delegates to LHS.
    let zero = arena.int_singleton(0.into());
    let r_int_x = arena.record([(x, int_ty), (y, bool_ty)]);
    let r_zero_x = arena.record([(x, zero)]);
    let d_real = arena.diff(r_int_x, r_zero_x);
    assert_eq!(record_field_type(&mut arena, d_real, x), Some(int_ty));
    assert!(record_with_field(&mut arena, d_real, x, bool_ty).is_some());
    assert!(record_fields(&mut arena, d_real).is_some());

    // Intersection with negated subtype preserves `TypeNode::Inter` arms.
    let neg_zero = arena.neg(r_zero_x);
    let inter_neg = arena.inter([r_int_x, neg_zero]);
    assert_eq!(record_field_type(&mut arena, inter_neg, x), Some(int_ty));
    assert!(record_with_field(&mut arena, inter_neg, x, bool_ty).is_some());
    assert!(record_fields(&mut arena, inter_neg).is_some());

    // Union with non-record arm yields `None` for projection, update, and field listing.
    let mixed_u = arena.union([r1, int_ty]);
    assert_eq!(record_field_type(&mut arena, mixed_u, x), None);
    assert_eq!(record_with_field(&mut arena, mixed_u, x, bool_ty), None);
    assert_eq!(record_fields(&mut arena, mixed_u), None);
    assert_eq!(record_with_field(&mut arena, int_ty, x, bool_ty), None);

    // Reverse SymId ordering in intersection (`Ordering::Greater` & trailing `lhs` fields) + `never` dup.
    let dup_never = arena.record([(x, int_ty), (x, arena.never)]);
    assert_eq!(dup_never, arena.never);
    let r_z = arena.record([(z, str_ty)]);
    let r_xy_closed = arena.closed_record([(x, int_ty), (y, bool_ty)]);
    let r_y_closed = arena.closed_record([(y, bool_ty)]);
    let r_z_closed = arena.closed_record([(z, str_ty)]);
    assert_eq!(
        arena.inter([r_z, r_int_x]),
        arena.record([(x, int_ty), (y, bool_ty), (z, str_ty)])
    );
    assert_eq!(arena.inter([r_y_closed, r_xy_closed]), arena.never);
    assert_eq!(arena.inter([r_z_closed, r_int_x]), arena.never);
    assert_eq!(arena.inter([r_int_x, r_z_closed]), arena.never);
    let r_x_bool = arena.record([(x, bool_ty)]);
    assert_eq!(arena.inter([r_int_x, r_x_bool]), arena.never);

    // `Ordering::Greater` in `intersect_common_fields`: first arm has `(y, z)`, second has `(x, z)`.
    let r_yz = arena.record([(y, bool_ty), (z, str_ty)]);
    let r_xz = arena.record([(x, int_ty), (z, str_ty)]);
    let u_yz_xz = arena.union([r_yz, r_xz]);
    let common = record_fields(&mut arena, u_yz_xz).unwrap();
    assert_eq!(common.len(), 1);
    assert_eq!(common[0].name, z);
}

#[test]
fn empty_record_clause_edge_cases() {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let y = interner.intern("y");
    let z = interner.intern("z");

    let mut arena = TypeArena::new();
    let empty_closed = arena.closed_record([]);
    let rx = arena.record([(x, arena.int_ty)]);
    let rx_bool = arena.record([(x, arena.bool_ty)]);
    let rx_t = arena.record([(x, arena.bool_true)]);
    let rx_f = arena.record([(x, arena.bool_false)]);
    let rxyz = arena.record([(x, arena.bool_ty), (y, arena.int_ty), (z, arena.str_ty)]);
    let closed_xy = arena.closed_record([(x, arena.bool_ty), (y, arena.int_ty)]);
    let closed_x_t = arena.closed_record([(x, arena.bool_true)]);
    let closed_x_f = arena.closed_record([(x, arena.bool_false)]);

    // Empty closed positive covered by union containing `any_struct` and another closed record.
    let u_with_top = arena.union([rx, arena.any_struct]);
    assert!(is_subtype(&arena, empty_closed, u_with_top).unwrap());
    let u_closed_empty = arena.union([rx, empty_closed]);
    assert!(is_subtype(&arena, empty_closed, u_closed_empty).unwrap());
    assert!(!is_subtype(&arena, empty_closed, rx).unwrap());

    // Open positive with unmentioned fields (`y`, `z`) covered by split on `x`.
    let split_x = arena.union([rx_t, rx_f]);
    assert!(is_subtype(&arena, rxyz, split_x).unwrap());

    // Closed positive with extra field `y` NOT covered by closed negatives missing `y`,
    // and open positive NOT covered by closed negative or wider open negative.
    let closed_split = arena.union([closed_x_t, closed_x_f]);
    assert!(!is_subtype(&arena, closed_xy, closed_split).unwrap());
    assert!(is_subtype(&arena, closed_xy, split_x).unwrap());
    let r_open_tx = arena.record([(x, arena.bool_true), (y, arena.int_ty)]);
    let rx_and_closed = arena.union([closed_xy, r_open_tx]);
    assert!(!is_subtype(&arena, rx_bool, rx_and_closed).unwrap());
}

#[test]
fn canonical_ty_doc_printing_is_allocation_order_independent() {
    let mut i1 = Interner::new();
    let a1 = i1.intern("alpha");
    let b1 = i1.intern("beta");
    let g1 = i1.intern("gamma");
    let mut arena1 = TypeArena::new();
    let r1 = arena1.record([
        (g1, arena1.bool_ty),
        (a1, arena1.int_ty),
        (b1, arena1.str_ty),
    ]);
    let c1 = arena1.closed_record([(b1, arena1.f64_ty), (a1, arena1.int_ty)]);

    // Reverse interning order so SymId numeric order is flipped!
    let mut i2 = Interner::new();
    let g2 = i2.intern("gamma");
    let b2 = i2.intern("beta");
    let a2 = i2.intern("alpha");
    let mut arena2 = TypeArena::new();
    let r2 = arena2.record([
        (a2, arena2.int_ty),
        (b2, arena2.str_ty),
        (g2, arena2.bool_ty),
    ]);
    let c2 = arena2.closed_record([(a2, arena2.int_ty), (b2, arena2.f64_ty)]);

    assert_eq!(
        format_type(&arena1, &i1, r1),
        "{ alpha: int, beta: Utf8String, gamma: bool }"
    );
    assert_eq!(format_type(&arena1, &i1, r1), format_type(&arena2, &i2, r2));
    assert_eq!(format_type(&arena1, &i1, c1), "{| alpha: int, beta: f64 |}");
    assert_eq!(format_type(&arena1, &i1, c1), format_type(&arena2, &i2, c2));
    assert_eq!(format_type(&arena1, &i1, arena1.any_struct), "{..}");
    let empty_closed = arena1.closed_record([]);
    assert_eq!(format_type(&arena1, &i1, empty_closed), "{}");
}

#[test]
fn empty_record_universe_disjunction_and_closed_open_inter_edges() {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let y = interner.intern("y");
    let z = interner.intern("z");
    let mut arena = TypeArena::new();

    let rx = arena.record([(x, arena.int_ty)]);
    let ry = arena.record([(y, arena.int_ty)]);
    let rz = arena.record([(z, arena.int_ty)]);
    let cx = arena.closed_record([(x, arena.int_ty)]);
    let rxy = arena.record([(x, arena.int_ty), (y, arena.int_ty)]);

    // Universe `{..} \ { x: int }` is non-empty, while `{..} \ ({ x: int } | {..})` is empty.
    assert_eq!(is_subtype(&arena, arena.any_struct, rx), Ok(false));
    let not_rx = arena.neg(rx);
    let univ_minus_rx = arena.inter([arena.any_struct, not_rx]);
    assert_eq!(is_empty(&arena, univ_minus_rx), Ok(false));
    let rx_or_univ = arena.union([rx, arena.any_struct]);
    let univ_diff = arena.diff(arena.any_struct, rx_or_univ);
    assert_eq!(is_empty(&arena, univ_diff), Ok(true));

    // Disjunction `rx | ry` vs `rx | rz`: `rx` directly hits `neg_set`, `ry` fails coverage.
    let lhs = arena.union([rx, ry]);
    let rhs = arena.union([rx, rz]);
    assert_eq!(is_subtype(&arena, lhs, rhs), Ok(false));

    // Closed `{| x: int |}` intersected with open `{ x: int, y: int }` is empty (`map.len != exact.len`).
    let closed_inter_open = arena.inter([cx, rxy]);
    assert_eq!(is_empty(&arena, closed_inter_open), Ok(true));

    // Closed `{| x: int |}` covered by `{..}` hits empty `active_fields` with surviving `{..}`.
    let cx_minus_univ = arena.diff(cx, arena.any_struct);
    assert_eq!(is_empty(&arena, cx_minus_univ), Ok(true));

    // Closed `{| x: int |}` intersected with closed `{| y: int |}` (equal len, different names),
    // exercised both via `arena.inter` and directly via `EmptyEngine::is_conj_diff_empty`.
    let cy = arena.closed_record([(y, arena.int_ty)]);
    let cx_inter_cy = arena.inter([cx, cy]);
    assert_eq!(is_empty(&arena, cx_inter_cy), Ok(true));
    let seven = arena.int_singleton(zed_num::Int::from(7));
    let cx_pos = arena.closed_record([(x, seven)]);
    let neg_any_s = arena.neg(arena.any_struct);
    let neg_rx_s = arena.neg(rx);
    let mut eng = zed_types::EmptyEngine::new(&arena);
    assert_eq!(eng.is_conj_diff_empty(vec![cx, cy], vec![]), Ok(true));
    assert_eq!(eng.is_conj_diff_empty(vec![cx, cx_pos], vec![]), Ok(false));
    assert_eq!(eng.is_subtype(neg_any_s, neg_rx_s), Ok(true));
    assert_eq!(eng.is_subtype(neg_rx_s, neg_any_s), Ok(false));

    // Pure negated record clauses (`pos_conj` & `pos_disj` both empty).
    let neg_rx = arena.neg(rx);
    assert_eq!(is_empty(&arena, neg_rx), Ok(false));
    let neg_any_struct = arena.neg(arena.any_struct);
    let neg_both = arena.inter([neg_rx, neg_any_struct]);
    let neg_both_in_struct = arena.inter([arena.any_struct, neg_both]);
    assert_eq!(is_empty(&arena, neg_both_in_struct), Ok(true));
    // Also exercise `TyDoc` union sorting with records + empty `Seq`/`Group` render paths.
    let u_rec_int = arena.union([rx, arena.int_ty]);
    assert_eq!(
        format_type(&arena, &interner, u_rec_int),
        "int | { x: int }"
    );
    let u_two_recs = arena.union([ry, rx]);
    assert_eq!(
        format_type(&arena, &interner, u_two_recs),
        "{ x: int } | { y: int }"
    );
    assert_eq!(zed_types::TyDoc::Seq(vec![]).render(), "");
    assert_eq!(
        zed_types::TyDoc::Seq(vec![zed_types::TyDoc::Text("ok".to_owned())]).render(),
        "ok"
    );
    assert_eq!(
        zed_types::TyDoc::Group {
            open: "(",
            sep: ", ",
            close: ")",
            parts: vec![],
        }
        .render(),
        "()"
    );
}

#[test]
fn record_ops_missing_ids_closed_update_and_inter_field_order() {
    use zed_intern::SymId;
    use zed_num::Int;
    use zed_types::{
        TypeId, record_field_type, record_fields, record_with_field, record_with_fields,
    };

    let mut a = TypeArena::new();
    let (x, y, z, it, bt) = (SymId(1), SymId(2), SymId(3), a.int_ty, a.bool_ty);
    let one = a.int_singleton(Int::one());

    // Missing/out-of-range `TypeId` returns `None` across all three record ops.
    let bad = TypeId(u32::MAX);
    assert_eq!(record_field_type(&mut a, bad, x), None);
    assert_eq!(record_with_field(&mut a, bad, x, one), None);
    assert_eq!(record_fields(&mut a, bad), None);

    // Closed record update, missing key sorting before present field (`Ordering::Greater`),
    // `Diff`, and recursive `Mu` record projections/updates.
    let closed_xy = a.closed_record([(x, it), (y, bt)]);
    let upd = record_with_field(&mut a, closed_xy, x, one);
    assert_eq!(upd.and_then(|t| record_field_type(&mut a, t, x)), Some(one));
    let (ry, rhs) = (a.record([(y, bt)]), a.closed_record([(x, one), (y, bt)]));
    assert_eq!(record_with_fields(&mut a, ry, &[(x, one)]), None);
    let diff_ty = a.diff(closed_xy, rhs);
    assert_eq!(record_field_type(&mut a, diff_ty, x), Some(it));
    assert!(record_with_field(&mut a, diff_ty, x, one).is_some());
    assert_eq!(record_fields(&mut a, diff_ty).map(|v| v.len()), Some(2));
    let self_v = a.mu_var(0);
    let body = a.record([(x, it), (z, self_v)]);
    let mu_rec = a.mu(Some(SymId(9)), body);
    assert!(mu_rec.is_ok());
    if let Ok(m) = mu_rec {
        assert_eq!(record_field_type(&mut a, m, x), Some(it));
        assert!(record_with_field(&mut a, m, x, one).is_some());
        assert_eq!(record_fields(&mut a, m).map(|v| v.len()), Some(2));
    }

    // Intersection of non-record-direct unions exercising both `Ordering::Less` and
    // `Ordering::Greater` in `union_inter_fields`.
    let r_yz = a.record([(y, bt), (z, it)]);
    let r_x = a.record([(x, it)]);
    let r_xz = a.record([(x, it), (z, bt)]);
    let u_y = a.union([ry, r_yz]);
    let u_x = a.union([r_x, r_xz]);
    let i_yx = a.inter([u_y, u_x]);
    let i_xy = a.inter([u_x, u_y]);
    assert_eq!(record_fields(&mut a, i_yx).map(|v| v.len()), Some(2));
    assert_eq!(record_fields(&mut a, i_xy).map(|v| v.len()), Some(2));
}
