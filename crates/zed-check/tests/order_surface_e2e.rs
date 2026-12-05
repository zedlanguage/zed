//! End-to-end surface Zed typechecking tests for `R3-02b2/seq-order`:
//! order propagation across `sort`/`sortBy`/`where`/`filter`/`map`/`reverse`/
//! `take`/`drop`/`slice`/`orderedValues`/`if`/`match`/`else`/bindings/callees,
//! `chunkBy` global-unique certificates & non-empty chunk types, sort-pruning
//! discharge, and `sliceByKey` order checks + verified repair round-trips.

use std::error::Error;

use zed_check::{
    ChunkByGrouping, E_UNPROVED_KEY_ORDER, Monotonicity, OrderDir, OrderKeyId, OrderRelation,
    RangeSliceKind, SeqOrderFact, SeqOrderPlan, SortPruningDecision, check_module_source,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{Decl, Expr, ExprId, Stmt};

type TestRes = Result<(), Box<dyn Error>>;
type Checked = (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
    Interner,
);

fn check(src: &str) -> Checked {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    (parsed, resolved, typed, interner)
}

fn stmt_rhs(
    parsed: &zed_syntax::ParseOutput,
    interner: &Interner,
    fn_name: &str,
    bind_name: &str,
) -> Result<ExprId, Box<dyn Error>> {
    for &did in &parsed.top_decls {
        if let Some(Decl::Function { name, body, .. }) = parsed.arena.decl(did)
            && interner.resolve(*name) == Some(fn_name)
            && let Some(Expr::Block { stmts, .. }) = parsed.arena.expr(*body)
        {
            for &sid in stmts {
                if let Some(Stmt::Bind { targets, value, .. }) = parsed.arena.stmt(sid)
                    && let Some(zed_syntax::ast::BindTarget::Name(sym)) = targets.first()
                    && interner.resolve(*sym) == Some(bind_name)
                {
                    return Ok(*value);
                }
            }
        }
    }
    Err(format!("missing binding `{bind_name}` in `{fn_name}`").into())
}

#[test]
fn full_pipeline_propagates_order_elides_sort_certifies_chunk_by_and_proves_slice_by_key() -> TestRes
{
    let src = "\
        pipeline(xs: [int]) = {\n\
            local a = xs.sortBy(x -> x);\n\
            local b = a.where(x -> x > 0);\n\
            local c = b.map(x -> x * 2 + 1);\n\
            local d = c.take(10);\n\
            local e = d.drop(1);\n\
            local f = e.slice(0..<5);\n\
            local g = f.sortBy(z -> z);\n\
            local h = g.chunkBy(w -> w);\n\
            local s = g.sliceByKey(10..=50);\n\
            (h, s)\n\
        };\n";
    let (parsed, resolved, typed, interner) = check(src);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(!typed.has_errors(), "{:?}", typed.diags);

    let id_a = stmt_rhs(&parsed, &interner, "pipeline", "a")?;
    let id_c = stmt_rhs(&parsed, &interner, "pipeline", "c")?;
    let id_g = stmt_rhs(&parsed, &interner, "pipeline", "g")?;
    let id_h = stmt_rhs(&parsed, &interner, "pipeline", "h")?;
    let id_s = stmt_rhs(&parsed, &interner, "pipeline", "s")?;

    assert_eq!(
        typed.sort_pruning_decision(id_a),
        Some(SortPruningDecision::StableSort)
    );
    assert!(matches!(
        typed.order_plan(id_c),
        Some(SeqOrderPlan::MapOrder {
            monotonicity: Monotonicity::StrictIncreasing,
            ..
        })
    ));
    assert_eq!(
        typed.sort_pruning_decision(id_g),
        Some(SortPruningDecision::ElideNoOp)
    );
    assert!(
        typed
            .sort_pruning_plan(id_g)
            .is_some_and(|p| p.verify_digest())
    );

    let cert = typed.chunk_by_cert(id_h).ok_or("missing chunkBy cert")?;
    assert!(cert.is_global_unique());
    assert!(cert.verify_digest());

    let slice_plan = typed
        .range_slice_plan(id_s)
        .ok_or("missing sliceByKey plan")?;
    assert!(slice_plan.order_proven);
    assert!(slice_plan.verify_digest());
    assert_eq!(
        slice_plan.kind,
        RangeSliceKind::KeyOrdered {
            key_id: OrderKeyId::identity(),
            dir: Some(OrderDir::Asc),
        }
    );
    Ok(())
}

#[test]
fn strict_opposite_uses_reverse_only_while_non_strict_opposite_stays_stable_sort() -> TestRes {
    let src = "\
        strict_rev() = {\n\
            local r = (0..<100).reverse();\n\
            local s1 = r.sortBy(x -> x);\n\
            local neg = (0..<100).map(x -> -x);\n\
            local s2 = neg.sort();\n\
            local set_rev = Set(3, 1, 2).reverse;\n\
            local s3 = set_rev.sort();\n\
            (s1, s2, s3)\n\
        };\n\
        non_strict_rev(xs: [int]) = {\n\
            local a = xs.sortBy(x -> x);\n\
            local r = a.reverse();\n\
            local s = r.sortBy(x -> x);\n\
            s\n\
        };\n";
    let (parsed, resolved, typed, interner) = check(src);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(!typed.has_errors(), "{:?}", typed.diags);

    for name in ["s1", "s2", "s3"] {
        let eid = stmt_rhs(&parsed, &interner, "strict_rev", name)?;
        assert_eq!(
            typed.sort_pruning_decision(eid),
            Some(SortPruningDecision::ReverseOnly),
            "{name} should discharge to ReverseOnly"
        );
    }
    let ns_s = stmt_rhs(&parsed, &interner, "non_strict_rev", "s")?;
    assert_eq!(
        typed.sort_pruning_decision(ns_s),
        Some(SortPruningDecision::StableSort)
    );
    Ok(())
}

#[test]
fn power_and_piecewise_monotonicity_in_map_and_field_algebra() -> TestRes {
    let src = "\
        struct Event { ts: int, score: int, label: Utf8String }\n\
        powers() = {\n\
            local pos = [0, 1, 2, 3].map(x -> x ^ 2);\n\
            local s_pos = pos.sortBy(x -> x);\n\
            local neg = [-5, -3, -1].map(x -> x ^ 2);\n\
            local s_neg = neg.sortBy(x -> x);\n\
            local mix = [-2, -1, 0, 1, 2].map(x -> x ^ 2);\n\
            local s_mix = mix.sortBy(x -> x);\n\
            local relu = [-2, -1, 0, 1, 2].map(x -> if x < 0 { 0 } else { x });\n\
            local s_relu = relu.sortBy(x -> x);\n\
            (s_pos, s_neg, s_mix, s_relu)\n\
        };\n\
        events_ops(evs: [Event]) = {\n\
            local by_ts = evs.sortBy(e -> e.ts);\n\
            local same_alpha = by_ts.sortBy(x -> x.ts);\n\
            local updated = by_ts.map(e -> e with { score = e.score + 1 });\n\
            local kept_sort = updated.sortBy(e -> e.ts);\n\
            local broken = by_ts.map(e -> e with { ts = 0 });\n\
            local resorted = broken.sortBy(e -> e.ts);\n\
            local rec_fwd = by_ts.map(e -> ({ ts: e.ts, s: e.score }));\n\
            local fwd_sort = rec_fwd.sortBy(e -> e.ts);\n\
            local buckets = by_ts.chunkBy(e -> e.ts div 60);\n\
            local proj = by_ts.map(e -> e.ts);\n\
            local proj_sort = proj.sortBy(t -> t);\n\
            local win = by_ts.sliceByKey(e -> e.ts, 100..=200);\n\
            (same_alpha, kept_sort, resorted, fwd_sort, buckets, proj_sort, win)\n\
        };\n";
    let (parsed, resolved, typed, interner) = check(src);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(!typed.has_errors(), "{:?}", typed.diags);

    for (fn_name, var, want) in [
        ("powers", "s_pos", SortPruningDecision::ElideNoOp),
        ("powers", "s_neg", SortPruningDecision::ReverseOnly),
        ("powers", "s_mix", SortPruningDecision::StableSort),
        ("powers", "s_relu", SortPruningDecision::ElideNoOp),
        ("events_ops", "same_alpha", SortPruningDecision::ElideNoOp),
        ("events_ops", "kept_sort", SortPruningDecision::ElideNoOp),
        ("events_ops", "resorted", SortPruningDecision::StableSort),
        ("events_ops", "fwd_sort", SortPruningDecision::ElideNoOp),
        ("events_ops", "proj_sort", SortPruningDecision::ElideNoOp),
    ] {
        let eid = stmt_rhs(&parsed, &interner, fn_name, var)?;
        assert_eq!(typed.sort_pruning_decision(eid), Some(want), "{var}");
    }

    let b_id = stmt_rhs(&parsed, &interner, "events_ops", "buckets")?;
    let b_cert = typed.chunk_by_cert(b_id).ok_or("missing buckets cert")?;
    assert!(b_cert.is_global_unique());
    assert_eq!(
        b_cert.monotonicity_witness,
        Some(Monotonicity::WeakIncreasing)
    );

    let w_id = stmt_rhs(&parsed, &interner, "events_ops", "win")?;
    assert!(typed.range_slice_plan(w_id).is_some_and(|p| p.order_proven));
    Ok(())
}

#[test]
fn chunk_by_proves_non_empty_inner_chunks_and_slice_by_key_repair_round_trips() -> TestRes {
    let chunk_src = "\
        first_of_chunk(xs: [int]) -> int = {\n\
            local cs = [1, 1, 2, 2].chunkBy(x -> x);\n\
            local c0 = cs[0];\n\
            c0[0]\n\
        };\n\
        empty_chunks() = [].chunkBy(x -> x);\n";
    let (_, res1, ty1, _) = check(chunk_src);
    assert!(res1.errors.is_empty(), "{:?}", res1.errors);
    assert!(!ty1.has_errors(), "{:?}", ty1.diags);

    let bad_src = "bad(xs: [int]) = xs.sliceByKey(10..=20);\n";
    let (_, _, bad_ty, _) = check(bad_src);
    assert!(bad_ty.has_errors());
    let diag = bad_ty
        .diags
        .as_slice()
        .iter()
        .find(|d| d.code.as_str() == E_UNPROVED_KEY_ORDER)
        .ok_or("expected E_UNPROVED_KEY_ORDER")?;
    assert!(!diag.repairs.is_empty());
    let repaired = diag.repairs[0].apply(bad_src, FileId(0))?;
    assert!(repaired.contains("xs.sortBy(x -> x).sliceByKey(10..=20)"));
    let (_, rep_res, rep_ty, _) = check(&repaired);
    assert!(rep_res.errors.is_empty(), "{:?}", rep_res.errors);
    assert!(!rep_ty.has_errors(), "{:?}", rep_ty.diags);

    let arr_where_bad = "\
        f(xs: [int]) = {\n\
            local ys = xs.where(x -> x > 0);\n\
            ys.sliceByKey(1..=5)\n\
        };\n";
    let (_, _, aw_ty, _) = check(arr_where_bad);
    assert!(
        aw_ty
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == E_UNPROVED_KEY_ORDER)
    );

    let map_ok = "\
        g() = {\n\
            local m = Map((1, \"a\"), (2, \"b\"));\n\
            local s = Set(3, 1, 2);\n\
            local a = m.sliceByKey(1..=2);\n\
            local b = s.sliceByKey(1, 3);\n\
            (a, b)\n\
        };\n";
    let (_, mr, mt, _) = check(map_ok);
    assert!(mr.errors.is_empty(), "{:?}", mr.errors);
    assert!(!mt.has_errors(), "{:?}", mt.diags);
    Ok(())
}

#[test]
fn control_flow_joins_callees_tuples_named_keys_and_bytes_slices() -> TestRes {
    let src = "\
        struct Row { dept: int, id: int }\n\
        key_fn(r: Row) -> int = r.id;\n\
        sorted_helper(xs: [int]) = xs.sortBy(x -> x);\n\
        early_unsorted(xs: [int], flag: bool) = {\n\
            if flag { return xs; };\n\
            xs.sortBy(x -> x)\n\
        };\n\
        demo(xs: [int], rows: [Row], pairs: [(int, int)], flag: bool) = {\n\
            local a = if flag { xs.sortBy(x -> x) } else { [] };\n\
            local s_if = a.sortBy(x -> x);\n\
            local b = sorted_helper(xs);\n\
            local s_call = b.sortBy(x -> x);\n\
            local u = early_unsorted(xs, flag);\n\
            local s_early = u.sortBy(x -> x);\n\
            local t = pairs.sortBy(p -> p[0]).sliceByKey(p -> p[0], 0..=10);\n\
            local comp = rows.sortBy(r -> (r.dept, r.id)).sortBy(r -> (r.dept, r.id));\n\
            local named = rows.sortBy(key_fn).sortBy(key_fn);\n\
            local s_desc = xs.sortByDesc(x -> x).sortBy(x -> x, #desc);\n\
            local filt = xs.sortBy(x -> x).filter(x -> x > 0).slice(0, 4);\n\
            local s_filt = filt.sortBy(x -> x);\n\
            local ov = Set(3, 1, 2).orderedValues.sort();\n\
            local bs = Bytes(1, 2, 3, 4).slice(0..<2).reverse().take(1);\n\
            local s_bs = bs.sort();\n\
            local k_arr = Map((1, 10), (2, 20)).keys.sort();\n\
            local m_br = match flag {\n\
                true -> [1, 2, 3],\n\
                false -> [4, 5, 6],\n\
            };\n\
            local s_match = m_br.sort();\n\
            (s_if, s_call, s_early, t, comp, named, s_desc, s_filt, ov, s_bs, k_arr, s_match)\n\
        };\n";
    let (parsed, resolved, typed, interner) = check(src);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(!typed.has_errors(), "{:?}", typed.diags);

    for (var, expected) in [
        ("s_if", SortPruningDecision::ElideNoOp),
        ("s_call", SortPruningDecision::ElideNoOp),
        ("s_early", SortPruningDecision::StableSort),
        ("comp", SortPruningDecision::ElideNoOp),
        ("named", SortPruningDecision::ElideNoOp),
        ("s_desc", SortPruningDecision::ElideNoOp),
        ("s_filt", SortPruningDecision::ElideNoOp),
        ("ov", SortPruningDecision::ElideNoOp),
        ("s_bs", SortPruningDecision::ElideNoOp),
        ("k_arr", SortPruningDecision::ElideNoOp),
        ("s_match", SortPruningDecision::ElideNoOp),
    ] {
        let eid = stmt_rhs(&parsed, &interner, "demo", var)?;
        assert_eq!(typed.sort_pruning_decision(eid), Some(expected), "{var}");
    }
    let t_id = stmt_rhs(&parsed, &interner, "demo", "t")?;
    assert!(typed.range_slice_plan(t_id).is_some_and(|p| p.order_proven));
    Ok(())
}

#[test]
fn diagnostics_cover_invalid_bounds_dirs_keys_and_arities() -> TestRes {
    let src = "\
        struct Rec { k: int, s: Utf8String }\n\
        bad_cases(xs: [int], fs: [f64], rs: [Rec]) = {\n\
            local a = xs.sort(#bogus);\n\
            local b = xs.sort(#asc, #desc);\n\
            local c = xs.sortBy();\n\
            local d = xs.sortByDesc(x -> x, #desc);\n\
            local e = fs.sort();\n\
            local f = xs.chunkBy();\n\
            local g = xs.sliceByKey();\n\
            local h = xs.sortBy(x -> x).sliceByKey(\"a\", \"z\");\n\
            local i = xs.sortBy(x -> x).sliceByKey(42);\n\
            local j = rs.sortBy(r -> r.k).sliceByKey(r -> r.s, \"a\", \"z\");\n\
            local k = xs.slice(42);\n\
            local l = xs.take();\n\
            local m = xs.filter();\n\
            local n = xs.filter(x -> x + 1);\n\
            local o = xs.reverse(1);\n\
            local p = [3, 1, 2].chunkBy(x -> x);\n\
            p\n\
        };\n";
    let (parsed, _, typed, interner) = check(src);
    assert!(typed.has_errors());
    assert!(
        typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == E_UNPROVED_KEY_ORDER)
    );
    assert!(
        typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == "E_TYPE_MISMATCH")
    );
    assert!(
        typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == "E_INVALID_KEY_TYPE")
    );
    assert!(
        typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == "E_ARITY_MISMATCH")
    );
    assert!(
        typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == "E_INVALID_OPERATOR")
    );

    let p_id = stmt_rhs(&parsed, &interner, "bad_cases", "p")?;
    assert_eq!(
        typed.chunk_by_cert(p_id).map(|c| c.grouping),
        Some(ChunkByGrouping::ContiguousRunsOnly)
    );

    let top_src = "top_sorted = [1, 2, 3].sort();\n";
    let (tp, tr, tt, _ti) = check(top_src);
    assert!(tr.errors.is_empty());
    assert!(!tt.has_errors());
    let def_id = tr.decl_def(tp.top_decls[0]).ok_or("missing top def")?;
    assert_eq!(
        tt.def_order_fact(def_id),
        SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::identity()))
    );
    Ok(())
}
