//! Targeted edge-case coverage suite for `R3-02b2/seq-order`:
//! `TypedUnit` order accessors, full field-algebra ops, nested tuple keys,
//! piecewise monotonicity edge cases, carrier widening, and filter/slice/chunk
//! corner cases.

use std::error::Error;

use zed_check::{
    ChunkByGrouping, E_UNPROVED_KEY_ORDER, Monotonicity, OrderDir, OrderKeyId, OrderRelation,
    SeqOrderFact, SeqOrderPlan, SortPruningDecision, TypedUnit, canonicalize_key_expr,
    classify_piecewise_monotonicity,
};
use zed_domains::{Congruence, IntDomain, Interval, KeyDomain, KeyExpr, PieceBranch};
use zed_intern::Interner;
use zed_num::Int;
use zed_syntax::ast::{AstArena, Expr, ExprId};

type TestRes = Result<(), Box<dyn Error>>;

struct CheckedMod {
    ast: AstArena,
    interner: Interner,
    unit: TypedUnit,
}

fn check_src(src: &str) -> CheckedMod {
    let mut interner = Interner::new();
    let (parsed, _resolved, unit) =
        zed_check::check_module_source(zed_span::FileId(0), src, &mut interner);
    CheckedMod {
        ast: parsed.arena,
        interner,
        unit,
    }
}

fn find_method_exprs(cm: &CheckedMod, method_name: &str) -> Vec<ExprId> {
    let mut out = Vec::new();
    for i in 0..cm.ast.expr_count() {
        let Ok(raw) = u32::try_from(i) else {
            break;
        };
        let id = ExprId(raw);
        if let Some(Expr::MethodCall { method, .. }) = cm.ast.expr(id)
            && cm.interner.resolve(*method) == Some(method_name)
        {
            out.push(id);
        }
    }
    out
}

fn find_field_exprs(cm: &CheckedMod, field_name: &str) -> Vec<ExprId> {
    let mut out = Vec::new();
    for i in 0..cm.ast.expr_count() {
        let Ok(raw) = u32::try_from(i) else {
            break;
        };
        let id = ExprId(raw);
        if let Some(Expr::Field { field, .. }) = cm.ast.expr(id)
            && cm.interner.resolve(*field) == Some(field_name)
        {
            out.push(id);
        }
    }
    out
}

fn find_call_exprs(cm: &CheckedMod, fn_name: &str) -> Vec<ExprId> {
    let mut out = Vec::new();
    for i in 0..cm.ast.expr_count() {
        let Ok(raw) = u32::try_from(i) else {
            break;
        };
        let id = ExprId(raw);
        if let Some(Expr::Call { callee, .. }) = cm.ast.expr(id)
            && let Some(Expr::Name(sym)) = cm.ast.expr(*callee)
            && cm.interner.resolve(*sym) == Some(fn_name)
        {
            out.push(id);
        }
    }
    out
}

#[test]
fn typed_unit_order_accessors_and_none_branches() -> TestRes {
    let src = "\
        main() = {\n\
            local xs = [1, 2, 3];\n\
            local s = xs.sort(#asc);\n\
            local c = s.chunkBy(x -> x);\n\
            local sl = s.sliceByKey(1..=2);\n\
            (c, sl)\n\
        };\n";
    let cm = check_src(src);
    assert!(cm.unit.diags.is_empty(), "{:?}", cm.unit.diags);
    let sort_id = *find_method_exprs(&cm, "sort")
        .first()
        .ok_or("missing sort")?;
    let chunk_id = *find_method_exprs(&cm, "chunkBy")
        .first()
        .ok_or("missing chunkBy")?;
    let slice_id = *find_method_exprs(&cm, "sliceByKey")
        .first()
        .ok_or("missing sliceByKey")?;

    assert_eq!(
        cm.unit.expr_order_fact(sort_id),
        SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::identity()))
    );
    assert_eq!(
        cm.unit.sort_pruning_decision(sort_id),
        Some(SortPruningDecision::ElideNoOp)
    );
    assert!(cm.unit.chunk_by_cert(sort_id).is_none());
    assert!(cm.unit.range_slice_plan(sort_id).is_none());
    assert!(cm.unit.sort_pruning_plan(chunk_id).is_none());
    assert!(cm.unit.sort_pruning_decision(chunk_id).is_none());
    assert!(cm.unit.chunk_by_cert(slice_id).is_none());
    assert!(cm.unit.range_slice_plan(slice_id).is_some());
    assert!(cm.unit.order_plan(ExprId(0)).is_none());
    Ok(())
}

#[test]
fn field_algebra_full_operator_matrix_and_canonicalize() -> TestRes {
    let interner = Interner::new();
    assert_eq!(
        canonicalize_key_expr(&KeyExpr::ConstInt(Int::from(7)), "id", &interner).as_deref(),
        Some("int:7")
    );
    let pw_nonlin = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![PieceBranch {
            domain: Interval::from_i64(0, 10),
            expr: KeyExpr::IntPow { coord: 0, exp: 2 },
        }],
    };
    assert!(canonicalize_key_expr(&pw_nonlin, "id", &interner).is_some_and(|s| s.contains("=>?")));

    let src = "\
        struct Rec { ts: int, score: int, alt: int }\n\
        main(recs: [Rec]) = {\n\
            local by_score = recs.sortBy(e -> e.score, #asc);\n\
            local c_neg = by_score.chunkBy(e -> -e.score);\n\
            local c_neg_lin = by_score.chunkBy(e -> -(e.score + 1));\n\
            local c_neg_div = by_score.chunkBy(e -> -(e.score div 2));\n\
            local c_add = by_score.chunkBy(e -> e.score + 1);\n\
            local c_add0 = by_score.chunkBy(e -> e.score + 0);\n\
            local c_zero = by_score.chunkBy(e -> e.score - e.score);\n\
            local c_sub = by_score.chunkBy(e -> e.score - 5);\n\
            local c_mul_l = by_score.chunkBy(e -> 2 * e.score + 1);\n\
            local c_mul_r = by_score.chunkBy(e -> e.score * 3);\n\
            local c_mul_bad = by_score.chunkBy(e -> e.score * e.score);\n\
            local c_div0 = by_score.chunkBy(e -> e.score div 0);\n\
            local c_pow = by_score.chunkBy(e -> e.score ^ 3);\n\
            local c_pow_bad = by_score.chunkBy(e -> (e.score + 1) ^ 2);\n\
            local c_mod = by_score.chunkBy(e -> e.score mod 5);\n\
            local c_multi = by_score.chunkBy(e -> e.score + e.alt);\n\
            local c_div_add_l = by_score.chunkBy(e -> (e.score div 2) + 1);\n\
            local c_div_add_r = by_score.chunkBy(e -> 1 + (e.score div 2));\n\
            local c_div_sub = by_score.chunkBy(e -> e.score - (e.score div 2));\n\
            local c_div_mul_l = by_score.chunkBy(e -> 2 * (e.score div 2));\n\
            local c_div_mul_r = by_score.chunkBy(e -> (e.score div 2) * 2);\n\
            local c_pow_neg = by_score.chunkBy(e -> e.score ^ (-1));\n\
            c_pow_neg\n\
        };\n";
    let cm = check_src(src);
    let chunks = find_method_exprs(&cm, "chunkBy");
    assert_eq!(chunks.len(), 21);
    let is_global: Vec<bool> = chunks
        .iter()
        .map(|&id| {
            cm.unit
                .chunk_by_cert(id)
                .map(|c| matches!(c.grouping, ChunkByGrouping::GlobalUniqueKeys { .. }))
                .ok_or("missing chunkBy cert")
        })
        .collect::<Result<_, _>>()?;
    let expected = [
        true, true, false, true, true, true, true, true, true, false, false, true, false, false,
        false, false, false, false, false, false, false,
    ];
    assert_eq!(is_global, expected);
    Ok(())
}

#[test]
fn key_extract_nested_tuples_blocks_opaque_and_map_edges() -> TestRes {
    let src = "\
        struct Rec { ts: int, score: int, alt: int }\n\
        helper(e: Rec) -> int = e.ts;\n\
        make_key() = (x: int) -> x;\n\
        main(recs: [Rec], pairs: [(int, int)], idx: int) = {\n\
            local s1 = recs.sortBy(e -> { e.ts });\n\
            local s2 = s1.sortBy(e -> e.ts);\n\
            local s3 = recs.sortBy(e -> { local k = e.ts; k });\n\
            local nested = recs.sortBy(e -> ((e.ts, e.score), e.alt));\n\
            local rec_tup = recs.sortBy(e -> (e.ts div 60, -e.score, helper(e)));\n\
            local p_tup = pairs.sortBy(p -> (p[0], p[1]));\n\
            local p_dyn = pairs.sortBy(p -> p[idx]);\n\
            local nums = [1, 2, 3];\n\
            local n_tup = nums.sortBy(x -> (x, x * 2, x + 1));\n\
            local n_call = nums.sortBy(make_key());\n\
            local n_zero = nums.sortBy(() -> 1);\n\
            local t_map = [1].map(x -> x + 1);\n\
            local c_map = nums.map(x -> 42);\n\
            (s2, s3, nested, rec_tup, p_tup, p_dyn, n_tup, n_call, n_zero, t_map, c_map)\n\
        };\n";
    let cm = check_src(src);
    let sorts = find_method_exprs(&cm, "sortBy");
    assert_eq!(sorts.len(), 10);
    assert_eq!(
        cm.unit.sort_pruning_decision(sorts[1]),
        Some(SortPruningDecision::ElideNoOp)
    );
    let maps = find_method_exprs(&cm, "map");
    assert_eq!(maps.len(), 2);
    assert_eq!(cm.unit.expr_order_fact(maps[0]), SeqOrderFact::Trivial);
    assert_eq!(
        cm.unit.expr_order_fact(maps[1]),
        SeqOrderFact::Ordered(OrderRelation::stable_asc(OrderKeyId::identity()))
    );
    Ok(())
}

#[test]
fn piecewise_monotonicity_edge_cases() -> TestRes {
    let base_dom = KeyDomain::Int(
        IntDomain::reduce(Interval::from_i64(0, 10), Congruence::top(), None)
            .ok_or("bad int domain")?,
    );
    let non_lin = vec![PieceBranch {
        domain: Interval::from_i64(0, 10),
        expr: KeyExpr::IntPow { coord: 0, exp: 2 },
    }];
    assert_eq!(
        classify_piecewise_monotonicity(&non_lin, &base_dom),
        Monotonicity::NonMonotone
    );
    let multi_coord = vec![PieceBranch {
        domain: Interval::from_i64(0, 10),
        expr: KeyExpr::IntLinear {
            terms: vec![(0, Int::zero()), (1, Int::one())],
            offset: Int::zero(),
        },
    }];
    assert_eq!(
        classify_piecewise_monotonicity(&multi_coord, &base_dom),
        Monotonicity::NonMonotone
    );
    let with_skips = vec![
        PieceBranch {
            domain: Interval::empty(),
            expr: KeyExpr::Coord(0),
        },
        PieceBranch {
            domain: Interval::from_i64(-10, -1),
            expr: KeyExpr::Coord(0),
        },
        PieceBranch {
            domain: Interval::from_i64(0, 10),
            expr: KeyExpr::IntLinear {
                terms: vec![(0, Int::zero()), (0, Int::from(2))],
                offset: Int::one(),
            },
        },
    ];
    assert_eq!(
        classify_piecewise_monotonicity(&with_skips, &base_dom),
        Monotonicity::StrictIncreasing
    );
    let uncovered = vec![PieceBranch {
        domain: Interval::from_i64(0, 5),
        expr: KeyExpr::Coord(0),
    }];
    assert_eq!(
        classify_piecewise_monotonicity(&uncovered, &base_dom),
        Monotonicity::NonMonotone
    );
    let gapped = vec![
        PieceBranch {
            domain: Interval::from_i64(0, 3),
            expr: KeyExpr::Coord(0),
        },
        PieceBranch {
            domain: Interval::from_i64(5, 10),
            expr: KeyExpr::Coord(0),
        },
    ];
    assert_eq!(
        classify_piecewise_monotonicity(&gapped, &base_dom),
        Monotonicity::NonMonotone
    );
    Ok(())
}

#[test]
fn propagate_desc_literals_trivial_ranges_match_never_and_free_discard() -> TestRes {
    let src = "\
        main(flag: bool, x: int) = {\n\
            local r_one = 5..=5;\n\
            local r_empty = 5..<5;\n\
            local d_strict = [10, 5, 1];\n\
            local d_weak = [10, 5, 5, 1];\n\
            local neg_var = [-x, 1];\n\
            local m = match flag {\n\
                true -> return [],\n\
                false -> [1, 2, 3],\n\
            };\n\
            local kept = discard(d_strict, v -> v > 2);\n\
            local box_one = { one: [1] };\n\
            local f_one = box_one.one;\n\
            (r_one, r_empty, d_weak, neg_var, m, kept, f_one)\n\
        };\n";
    let cm = check_src(src);
    assert!(cm.unit.diags.is_empty(), "{:?}", cm.unit.diags);
    let discards = find_call_exprs(&cm, "discard");
    assert_eq!(discards.len(), 1);
    assert_eq!(
        cm.unit.expr_order_fact(discards[0]),
        SeqOrderFact::Ordered(OrderRelation::new(
            OrderKeyId::identity(),
            OrderDir::Desc,
            true,
            true,
        ))
    );
    assert!(matches!(
        cm.unit.order_plan(discards[0]),
        Some(SeqOrderPlan::FilterOrder { .. })
    ));
    let ones = find_field_exprs(&cm, "one");
    assert_eq!(ones.len(), 1);
    assert_eq!(cm.unit.expr_order_fact(ones[0]), SeqOrderFact::Trivial);
    Ok(())
}

#[test]
fn filter_ordered_values_chunk_edges_and_slice_carrier_widening() -> TestRes {
    let src = "\
        main(flag: bool, f32s: [f32]) = {\n\
            local nums = [1, 2, 3];\n\
            local pred = (x: int) -> x > 1;\n\
            local f1 = nums.filter(pred);\n\
            local f2 = nums.filter((i, x) -> x > i);\n\
            local f_set = Set(1, 2, 3).filter(x -> x > 1);\n\
            local maybe_f = if flag { (x: int) -> x > 0 } else { #missing };\n\
            local f_atom = nums.filter(maybe_f);\n\
            local ov_arr = nums.orderedValues;\n\
            local ov_rng = (1..=5).orderedValues;\n\
            local ov_set = Set(1, 2, 3).orderedValues;\n\
            local m_chunks = Map((1, 10), (2, 20)).chunkBy(v -> v);\n\
            local nested_chunks = nums.chunkBy(x -> x).chunkBy(c -> c);\n\
            local bool_sl = [false, true].sort().sliceByKey(false, true);\n\
            local f64_sl = [1.5, 2.5].sort().sliceByKey(1.0, 3.0);\n\
            local f32_sl = f32s.sort().sliceByKey(1.0, 3.0);\n\
            local union_b = if flag { [true] } else { [false] };\n\
            local union_sl = union_b.sort().sliceByKey(false, true);\n\
            local tup_sl = [(1, \"a\"), (2, \"b\")].sortBy(p -> p[0]).sliceByKey(1..=2);\n\
            local f64_rng = [1.5, 2.5].sort().sliceByKey(1.0..=2.0);\n\
            (f1, f2, f_set, f_atom, ov_arr, ov_rng, ov_set, m_chunks, nested_chunks, bool_sl, f64_sl, f32_sl, union_sl, tup_sl, f64_rng)\n\
        };\n";
    let cm = check_src(src);
    let ovs = find_field_exprs(&cm, "orderedValues");
    assert_eq!(ovs.len(), 3);
    for id in ovs {
        assert!(matches!(
            cm.unit.order_plan(id),
            Some(SeqOrderPlan::OrderedValues { .. })
        ));
    }
    let filters = find_method_exprs(&cm, "filter");
    assert_eq!(filters.len(), 4);
    assert_eq!(
        cm.unit.expr_order_fact(filters[2]),
        SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::identity()))
    );
    let slices = find_method_exprs(&cm, "sliceByKey");
    assert_eq!(slices.len(), 6);
    for id in slices {
        assert!(cm.unit.range_slice_plan(id).is_some());
    }
    Ok(())
}

#[test]
fn slice_take_and_non_collection_error_edges() -> TestRes {
    let src = "\
        take_never(xs: [int], n: never) = (xs.take(n), xs.sliceByKey(n, 5));\n\
        union_unbounded(xs: [int], flag: bool) = {\n\
            local late_s = [\"a\", \"b\"].filter(s -> true);\n\
            local u1 = if flag { xs } else { [\"a\", \"b\"] };\n\
            local u2 = if flag { [1, 2] } else { late_s };\n\
            local box_r = { r: 5..=5 };\n\
            (u1.sort(), u2.sort(), box_r.r)\n\
        };\n\
        main(flag: bool, pairs: [(int, int)]) -> [int] = {\n\
            local nums = [1, 2, 3];\n\
            local bad_recv = 123.sort();\n\
            local bad_arity = nums.sliceByKey(1, 2, 3);\n\
            local bad_tuple_key = nums.sortBy(p -> p[0]).sliceByKey(1..=2);\n\
            local oob_tuple_key = pairs.sortBy(p -> p[9]).sliceByKey(1..=2);\n\
            local missing_field_key = nums.sortBy(e -> e.missing).sliceByKey(1..=2);\n\
            local bad_take = nums.take(\"bad\");\n\
            local empty_rng_sl = nums.slice(5..<5);\n\
            nums\n\
        };\n";
    let cm = check_src(src);
    assert!(!cm.unit.diags.is_empty());
    Ok(())
}

#[test]
fn soundness_guards_non_map_keys_shadowing_nonstrict_singleton_and_map_val() -> TestRes {
    let src = "\
        struct Vault { keys: [int] }\n\
        struct Row { a: int, b: int }\n\
        vault_check(v: Vault) = v.keys.sliceByKey(1..=5);\n\
        shadow_check(rows: [Row]) = {\n\
            local k = (r: Row) -> r.a;\n\
            local s1 = rows.sortBy(k);\n\
            {\n\
                local k = (r: Row) -> r.b;\n\
                s1.sortBy(k)\n\
            }\n\
        };\n\
        singleton_check() = {\n\
            local dups = [5, 5, 5];\n\
            local ns_single = dups.sliceByKey(5..=5);\n\
            local ns_empty = dups.sliceByKey(5..<5);\n\
            local st_single = [1, 2, 3].sliceByKey(2..=2);\n\
            (ns_single, ns_empty, st_single)\n\
        };\n\
        map_val_bad() = Map((1, \"z\"), (2, \"a\")).sliceByKey(v -> v, \"a\", \"z\");\n";
    let cm = check_src(src);
    let slices = find_method_exprs(&cm, "sliceByKey");
    assert_eq!(slices.len(), 5);
    // 0: v.keys.sliceByKey -> rejected (Vault.keys is not Map.keys!)
    assert!(
        cm.unit
            .range_slice_plan(slices[0])
            .is_some_and(|p| !p.order_proven)
    );
    // 1: [5, 5, 5].sliceByKey(5..=5) -> non-strict input must NOT collapse to Trivial!
    assert_eq!(
        cm.unit.expr_order_fact(slices[1]),
        SeqOrderFact::Ordered(OrderRelation::stable_asc(OrderKeyId::identity()))
    );
    // 2: [5, 5, 5].sliceByKey(5..<5) -> empty range IS Trivial.
    assert_eq!(cm.unit.expr_order_fact(slices[2]), SeqOrderFact::Trivial);
    // 3: [1, 2, 3].sliceByKey(2..=2) -> strict input singleton IS Trivial.
    assert_eq!(cm.unit.expr_order_fact(slices[3]), SeqOrderFact::Trivial);
    // 4: Map.sliceByKey(v -> v, ...) -> rejected (Map is ordered by map_key, NOT value id!).
    assert!(
        cm.unit
            .range_slice_plan(slices[4])
            .is_some_and(|p| !p.order_proven)
    );
    let unproved_count = cm
        .unit
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code.as_str() == E_UNPROVED_KEY_ORDER)
        .count();
    assert_eq!(unproved_count, 2);

    // Shadowed local key `k` has a distinct DefId -> MUST NOT elide sort!
    let sorts = find_method_exprs(&cm, "sortBy");
    assert_eq!(sorts.len(), 2);
    assert_eq!(
        cm.unit.sort_pruning_decision(sorts[1]),
        Some(SortPruningDecision::StableSort)
    );
    Ok(())
}
