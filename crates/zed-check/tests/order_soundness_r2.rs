//! Round 2 soundness regression suite for `R3-02b2/seq-order`:
//! covers float/non-int carrier monotonicity guards, `Map` chained `sliceByKey`
//! and value-operation order isolation, bare `sliceByKey` sort-key type tracking,
//! control-statement lambda rejection & fallible `sortBy` atom preservation,
//! exhaustive callable early-return collection & closed-key export rules,
//! user-preempted `where`/`keys`/`discard`, and non-function `Inter` bounds.

use std::error::Error;

use zed_check::{
    E_UNPROVED_KEY_ORDER, Monotonicity, SeqOrderFact, SortPruningDecision, TypedUnit,
    check_module_source, classify_key_expr_monotonicity, classify_witness_monotonicity,
};
use zed_domains::{
    CatalogEntry, EdgeInvertibility, INJECTIVITY_CATALOG_VERSION, InjectivityWitness, KeyDomain,
    KeyExpr, WitnessDetail,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::FileId;
use zed_syntax::ast::{AstArena, Decl, Expr, ExprId, Stmt};

type TestRes = Result<(), Box<dyn Error>>;

struct Checked {
    ast: AstArena,
    top_decls: Vec<zed_syntax::ast::DeclId>,
    interner: Interner,
    unit: TypedUnit,
}

fn check(src: &str) -> Checked {
    let mut interner = Interner::new();
    let (parsed, _resolved, unit) = check_module_source(FileId(0), src, &mut interner);
    Checked {
        ast: parsed.arena,
        top_decls: parsed.top_decls,
        interner,
        unit,
    }
}

fn stmt_rhs(c: &Checked, fn_name: &str, bind_name: &str) -> Result<ExprId, Box<dyn Error>> {
    for &did in &c.top_decls {
        if let Some(Decl::Function { name, body, .. }) = c.ast.decl(did)
            && c.interner.resolve(*name) == Some(fn_name)
            && let Some(Expr::Block { stmts, .. }) = c.ast.expr(*body)
        {
            for &sid in stmts {
                if let Some(Stmt::Bind { targets, value, .. }) = c.ast.stmt(sid)
                    && let Some(zed_syntax::ast::BindTarget::Name(sym)) = targets.first()
                    && c.interner.resolve(*sym) == Some(bind_name)
                {
                    return Ok(*value);
                }
            }
        }
    }
    Err(format!("missing `{bind_name}` in `{fn_name}`").into())
}

fn has_code(c: &Checked, code: &str) -> bool {
    c.unit
        .diags
        .as_slice()
        .iter()
        .any(|d| d.code.as_str() == code)
}

#[test]
fn defect1_float_and_non_int_carriers_never_monotone_or_folded_constant() -> TestRes {
    let unb = KeyDomain::Unbounded;
    let lin = KeyExpr::IntLinear {
        terms: vec![(0, Int::from(2))],
        offset: Int::zero(),
    };
    let rlin = KeyExpr::RatLinear {
        terms: vec![(0, Rat::one())],
        offset: Rat::zero(),
    };
    let div = KeyExpr::Div {
        inner: Box::new(KeyExpr::Coord(0)),
        divisor: Int::from(2),
    };
    assert_eq!(
        classify_key_expr_monotonicity(&lin, &unb, None),
        Monotonicity::NonMonotone
    );
    assert_eq!(
        classify_key_expr_monotonicity(&rlin, &unb, None),
        Monotonicity::NonMonotone
    );
    assert_eq!(
        classify_key_expr_monotonicity(&div, &unb, None),
        Monotonicity::NonMonotone
    );
    let w_int = InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::StrictMonotone,
        invertibility: EdgeInvertibility::Injective,
        requires_collision_atom: false,
        sub_witnesses: vec![],
        detail: WitnessDetail::MonotoneIntAffine {
            slope: Int::from(2),
            offset: Int::zero(),
        },
    };
    let w_rat = InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::StrictMonotone,
        invertibility: EdgeInvertibility::Injective,
        requires_collision_atom: false,
        sub_witnesses: vec![],
        detail: WitnessDetail::MonotoneRatAffine {
            slope: Rat::one(),
            offset: Rat::zero(),
        },
    };
    assert_eq!(
        classify_witness_monotonicity(&w_int, &unb),
        Monotonicity::NonMonotone
    );
    assert_eq!(
        classify_witness_monotonicity(&w_rat, &unb),
        Monotonicity::NonMonotone
    );

    let src = "\
        struct FRec { k: f64 }\n\
        f_checks(xs: [f64], rs: [FRec]) = {\n\
            local s_dbl = Set(1e308, 1.5e308).map(x -> x + x);\n\
            local s_rev = s_dbl.reverse().sort();\n\
            local f_sub = xs.map(x -> x - x);\n\
            local r_sort = rs.sortBy(r -> r.k).sortByDesc(r -> r.k + r.k);\n\
            local c_int = xs.map(x -> 42);\n\
            local c_neg = xs.map(x -> -1);\n\
            local c_bool = xs.map(x -> true);\n\
            local c_atom = xs.map(x -> #ok);\n\
            (s_rev, f_sub, r_sort, c_int, c_neg, c_bool, c_atom)\n\
        };\n";
    let c = check(src);
    assert_eq!(
        c.unit.expr_order_fact(stmt_rhs(&c, "f_checks", "s_dbl")?),
        SeqOrderFact::Unknown
    );
    assert_eq!(
        c.unit
            .sort_pruning_decision(stmt_rhs(&c, "f_checks", "s_rev")?),
        Some(SortPruningDecision::StableSort)
    );
    assert_eq!(
        c.unit.expr_order_fact(stmt_rhs(&c, "f_checks", "f_sub")?),
        SeqOrderFact::Unknown
    );
    assert_eq!(
        c.unit
            .sort_pruning_decision(stmt_rhs(&c, "f_checks", "r_sort")?),
        Some(SortPruningDecision::StableSort)
    );
    for name in ["c_int", "c_neg", "c_bool", "c_atom"] {
        assert!(
            matches!(
                c.unit.expr_order_fact(stmt_rhs(&c, "f_checks", name)?),
                SeqOrderFact::Ordered(_)
            ),
            "{name} should be constant-ordered"
        );
    }
    Ok(())
}

#[test]
fn defect2_map_chained_slice_and_value_op_isolation() -> TestRes {
    let ok_src = "\
        ok_maps() = {\n\
            local s1 = Map((1, \"b\"), (2, \"a\")).sliceByKey(1..=2);\n\
            local s2 = s1.sliceByKey(1..=2);\n\
            local st = Map((1, \"b\"), (2, \"a\")).sliceByKey(1..=1);\n\
            local st2 = st.sliceByKey(1..=2);\n\
            local mw = s1.where(v -> v != \"\");\n\
            local mw2 = mw.sliceByKey(1..=2);\n\
            local md = discard(s1, v -> v != \"\");\n\
            local md2 = md.sliceByKey(1..=2);\n\
            local m2 = Map((\"a\", 1), (\"b\", 2)).map(v -> 7);\n\
            local m2s = m2.sliceByKey(\"a\", \"z\");\n\
            (s2, st2, mw2, md2, m2s)\n\
        };\n";
    let ok_c = check(ok_src);
    assert!(!ok_c.unit.has_errors(), "{:?}", ok_c.unit.diags);
    for name in ["s2", "st2", "mw2", "md2", "m2s"] {
        let id = stmt_rhs(&ok_c, "ok_maps", name)?;
        assert!(
            ok_c.unit
                .range_slice_plan(id)
                .is_some_and(|p| p.order_proven),
            "{name} must be proven"
        );
    }

    let bad_s1 = "f() = Map((1, \"b\"), (2, \"a\")).sliceByKey(1..=2).sliceByKey(\"a\", \"z\");\n";
    assert!(has_code(&check(bad_s1), "E_TYPE_MISMATCH"));

    let bad_st = "f() = Map((1, \"b\"), (2, \"a\")).sliceByKey(1..=1).sliceByKey(\"a\", \"z\");\n";
    assert!(has_code(&check(bad_st), "E_TYPE_MISMATCH"));

    let bad_m2 = "f() = Map((\"a\", 1), (\"b\", 2)).map(v -> 7).sliceByKey(0..=10);\n";
    assert!(has_code(&check(bad_m2), "E_TYPE_MISMATCH"));

    let bad_ov = "\
        f() = {\n\
            local s1 = Map((1, \"b\"), (2, \"a\")).sliceByKey(1..=2);\n\
            local arr = s1.orderedValues;\n\
            local r = s1.reverse();\n\
            local t = s1.take(2);\n\
            local d = s1.drop(1);\n\
            local sl = s1.slice(0..<2);\n\
            local fl = s1.filter(v -> v != \"\");\n\
            local bad = arr.sliceByKey(\"a\", \"z\");\n\
            (r, t, d, sl, fl, bad)\n\
        };\n";
    let ov_c = check(bad_ov);
    assert!(has_code(&ov_c, E_UNPROVED_KEY_ORDER));
    for name in ["arr", "r", "t", "d", "sl", "fl"] {
        assert_eq!(
            ov_c.unit.expr_order_fact(stmt_rhs(&ov_c, "f", name)?),
            SeqOrderFact::Unknown,
            "{name} must NOT leak map_key order"
        );
    }

    let bad_arr_chain = "\
        f(xs: [int]) = xs.where(x -> x > 0).where(x -> x < 10).sliceByKey(1..=5);\n";
    assert!(has_code(&check(bad_arr_chain), E_UNPROVED_KEY_ORDER));
    Ok(())
}

#[test]
fn defect3_bare_slice_by_key_enforces_actual_sort_key_type() -> TestRes {
    let base = "\
        to_tag(x: int) -> Utf8String = if x > 0 { \"pos\" } else { \"neg\" };\n\
        is_pos(x: int) -> bool = x > 0;\n\
        by_tag(xs: [int]) = xs.sortBy(to_tag);\n";

    let ok_src = format!(
        "{base}\
        ok_fn(xs: [int], flag: bool) = {{\n\
            local a = xs.sortBy(to_tag).sliceByKey(to_tag, \"a\", \"z\");\n\
            local b = xs.sortBy(is_pos).sliceByKey(is_pos, false, true);\n\
            local c = by_tag(xs).sliceByKey(to_tag, \"a\", \"z\");\n\
            local d = (if flag {{ xs.sortBy(to_tag) }} else {{ [] }}).sliceByKey(to_tag, \"a\", \"z\");\n\
            (a, b, c, d)\n\
        }};\n"
    );
    let ok_c = check(&ok_src);
    assert!(!ok_c.unit.has_errors(), "{:?}", ok_c.unit.diags);

    // Bare 2-arg sliceByKey on a non-identity sorted sequence must be rejected because
    // runtime comparison without an explicit projector compares raw elements directly.
    for bare_non_id in [
        "bare1(xs: [int]) = xs.sortBy(to_tag).sliceByKey(\"a\", \"z\");\n",
        "bare2(xs: [int]) = xs.sortBy(x -> x > 0).sliceByKey(false, true);\n",
        "bare3(xs: [int]) = by_tag(xs).sliceByKey(\"a\", \"z\");\n",
        "bare4(xs: [int], flag: bool) = (if flag { xs.sortBy(to_tag) } else { [] }).sliceByKey(\"a\", \"z\");\n",
    ] {
        let c = check(&format!("{base}{bare_non_id}"));
        assert!(
            has_code(&c, E_UNPROVED_KEY_ORDER),
            "expected E_UNPROVED_KEY_ORDER for bare non-identity {bare_non_id}, got {:?}",
            c.unit.diags
        );
    }

    for bad_tail in [
        "bad1(xs: [int]) = xs.sortBy(to_tag).sliceByKey(0..=10);\n",
        "bad2(xs: [int]) = xs.sortBy(x -> x > 0).sliceByKey(0..=10);\n",
        "bad3(xs: [int]) = by_tag(xs).sliceByKey(0..=10);\n",
        "bad4(xs: [int], flag: bool) = (if flag { xs.sortBy(to_tag) } else { [] }).sliceByKey(0..=10);\n",
        "bad5(xs: [int]) = xs.sortBy(to_tag).sliceByKey(to_tag, 0..=10);\n",
    ] {
        let c = check(&format!("{base}{bad_tail}"));
        assert!(
            has_code(&c, "E_TYPE_MISMATCH"),
            "expected mismatch for {bad_tail}"
        );
    }
    Ok(())
}

#[test]
fn defect4_control_stmt_lambdas_and_fallible_sort_callbacks() -> TestRes {
    let src = "\
        f(xs: [int], flag: bool) = {\n\
            local s = xs.sortBy(x -> x);\n\
            local s_if_ret = s.sortBy(x -> { if x == 0 { return 999; }; x });\n\
            local s_ret = s.sortBy(x -> { return -x; x });\n\
            local s_bind_ret = s.sortBy(x -> { _ = if x == 0 { return 999; } else { 0 }; x });\n\
            local m_ret = [1, 2, 3].map(x -> { if x == 2 { return -100; }; x });\n\
            local s_div_atom = s.sortBy(x -> { _ = 1 div x; x });\n\
            local cb = if flag { (x: int) -> x } else { #missing };\n\
            local s_fn_atom = [1].sortBy(cb);\n\
            (s_if_ret, s_ret, s_bind_ret, m_ret, s_div_atom, s_fn_atom)\n\
        };\n";
    let c = check(src);
    for name in ["s_if_ret", "s_ret", "s_bind_ret", "s_div_atom", "s_fn_atom"] {
        let id = stmt_rhs(&c, "f", name)?;
        assert_eq!(
            c.unit.sort_pruning_decision(id),
            Some(SortPruningDecision::StableSort),
            "{name} must NOT elide or reverse"
        );
        assert!(
            c.unit
                .sort_pruning_plan(id)
                .is_some_and(|p| p.verify_digest()),
            "{name} digest invalid"
        );
    }
    // `_ = 1 div x;` inside `s_div_atom` must propagate `#divByZero`
    // into the callback's return type rather than silently dropping it!
    let div_id = stmt_rhs(&c, "f", "s_div_atom")?;
    let div_ty = c.unit.expr_type(div_id).ok_or("missing s_div_atom type")?;
    assert!(
        zed_types::has_atoms(&c.unit.arena, div_ty),
        "expected s_div_atom callback to propagate #divByZero atom"
    );
    assert_eq!(
        c.unit.expr_order_fact(stmt_rhs(&c, "f", "m_ret")?),
        SeqOrderFact::Unknown
    );
    Ok(())
}

#[test]
fn defect5_compound_early_returns_and_param_dependent_callee_keys() -> TestRes {
    let src = "\
        struct Box { v: int }\n\
        id_i(n: int) -> int = n;\n\
        top_key(x: int) -> int = x;\n\
        f_bin(xs: [int], flag: bool) = {\n\
            _ = 1 + (if flag { return xs; } else { 0 });\n\
            xs.sortBy(x -> x)\n\
        };\n\
        f_guard(xs: [int], n: int) = {\n\
            _ = match n {\n\
                k where (if k == 0 { return xs; } else { true }) -> k,\n\
                _ -> 0,\n\
            };\n\
            xs.sortBy(x -> x)\n\
        };\n\
        f_compound(xs: [int], flag: bool, b: Box) = {\n\
            _ = (id_i(if flag { return xs; } else { 0 }), [-(if flag { return xs; } else { 0 })]);\n\
            _ = { v: if flag { return xs; } else { 0 } };\n\
            _ = b with { v = if flag { return xs; } else { 0 } };\n\
            _ = for y in (0..=(if flag { return xs; } else { 1 })) where y >= 0 { y };\n\
            xs.sortBy(x -> x)\n\
        };\n\
        sort_with(xs: [int], k: (int) -> int) = xs.sortBy(k);\n\
        local_fn_sort(xs: [int], c: int) = {\n\
            k(x: int) -> int = x * c;\n\
            xs.sortBy(k)\n\
        };\n\
        by_top(xs: [int]) = xs.sortBy(top_key);\n\
        by_tuple(bs: [Box]) = bs.sortBy(b -> ((b.v, b.v), b.v));\n\
        by_tuple_param(bs: [Box], k: (Box) -> int) = bs.sortBy(b -> (b.v, k(b)));\n\
        by_chunk(xs: [int]) = xs.sortBy(x -> x).chunkBy(x -> x);\n\
        driver(xs: [int], flag: bool, n: int, b: Box, bs: [Box]) = {\n\
            local s_bin = f_bin(xs, flag).sortBy(x -> x);\n\
            local s_guard = f_guard(xs, n).sortBy(x -> x);\n\
            local s_comp = f_compound(xs, flag, b).sortBy(x -> x);\n\
            local sw = if flag { sort_with(xs, x -> x) } else { sort_with(xs, x -> -x) };\n\
            local s_sw = sw.sortBy(x -> x);\n\
            local s_loc = local_fn_sort(xs, 1).sortBy(x -> x);\n\
            local s_top = by_top(xs).sortBy(top_key);\n\
            local s_tup = by_tuple(bs).sortBy(e -> ((e.v, e.v), e.v));\n\
            local s_tbad = by_tuple_param(bs, e -> e.v).sortBy(e -> e.v);\n\
            local s_chk = by_chunk(xs);\n\
            (s_bin, s_guard, s_comp, s_sw, s_loc, s_top, s_tup, s_tbad, s_chk)\n\
        };\n";
    let c = check(src);
    assert!(!c.unit.has_errors(), "{:?}", c.unit.diags);
    for name in ["s_bin", "s_guard", "s_comp", "s_sw", "s_loc", "s_tbad"] {
        assert_eq!(
            c.unit.sort_pruning_decision(stmt_rhs(&c, "driver", name)?),
            Some(SortPruningDecision::StableSort),
            "{name} must stay StableSort"
        );
    }
    assert_eq!(
        c.unit.expr_order_fact(stmt_rhs(&c, "driver", "sw")?),
        SeqOrderFact::Unknown
    );
    assert_eq!(
        c.unit
            .sort_pruning_decision(stmt_rhs(&c, "driver", "s_top")?),
        Some(SortPruningDecision::ElideNoOp)
    );
    assert_eq!(
        c.unit
            .sort_pruning_decision(stmt_rhs(&c, "driver", "s_tup")?),
        Some(SortPruningDecision::ElideNoOp)
    );
    assert!(matches!(
        c.unit.expr_order_fact(stmt_rhs(&c, "driver", "s_chk")?),
        SeqOrderFact::Ordered(_)
    ));
    Ok(())
}

#[test]
fn defect6_user_preempted_methods_and_non_fn_intersection_slice_bounds() -> TestRes {
    let preempt_src = "\
        where(xs: [int], n: int) -> [int] = xs.reverse();\n\
        discard(xs: [int], n: int) -> [int] = [3, 1, 2];\n\
        keys(m: Map(int, int)) -> [int] = [3, 1, 2];\n\
        check_preempt(xs: [int]) = {\n\
            local s = xs.sortBy(x -> x);\n\
            local s_w = s.where(1).sortBy(x -> x);\n\
            local s_d = discard(s, 1).sortBy(x -> x);\n\
            local m = Map((1, 10), (2, 20));\n\
            local k_bad = m.keys.sliceByKey(1..=2);\n\
            (s_w, s_d, k_bad)\n\
        };\n";
    let pc = check(preempt_src);
    assert_eq!(
        pc.unit
            .sort_pruning_decision(stmt_rhs(&pc, "check_preempt", "s_w")?),
        Some(SortPruningDecision::StableSort)
    );
    assert_eq!(
        pc.unit
            .sort_pruning_decision(stmt_rhs(&pc, "check_preempt", "s_d")?),
        Some(SortPruningDecision::StableSort)
    );
    assert!(has_code(&pc, E_UNPROVED_KEY_ORDER));

    let inter_src = "\
        type Cross = ((int, bool) | (bool, int)) & ((int, true) | (bool, false));\n\
        type OverKey = ((int) -> int) & ((Utf8String) -> Utf8String);\n\
        check_inter(lo: Cross, hi: Cross, xs: [int], k: OverKey) = {\n\
            local sl = [lo].sliceByKey(lo, hi);\n\
            local sl_fn = xs.sortBy(k).sliceByKey(k, 1..=2);\n\
            (sl, sl_fn)\n\
        };\n";
    let ic = check(inter_src);
    assert!(!ic.unit.has_errors(), "{:?}", ic.unit.diags);
    assert!(
        ic.unit
            .range_slice_plan(stmt_rhs(&ic, "check_inter", "sl")?)
            .is_some_and(|p| p.order_proven)
    );
    assert!(
        ic.unit
            .range_slice_plan(stmt_rhs(&ic, "check_inter", "sl_fn")?)
            .is_some_and(|p| p.order_proven)
    );
    Ok(())
}
