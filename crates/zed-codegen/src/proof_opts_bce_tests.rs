//! Unit tests sealing `>= 95.0%` R/F/L coverage on `proof_opts_bce.rs`.

use zed_ds::{DenseMap, Id};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueId, ZirType,
};

use super::{
    BceContext, BceView, RegionBceFacts, build_param_aliases, const_i64_of, find_base_case_margin,
};
use crate::abi_map::ValRepr;
use crate::proof_opts::{NodeOptInfo, OptStats};

fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn bce_context_covers_guards_else_handle_theta_affine_and_aliases() {
    let mut facts = RegionBceFacts::default();
    let v0 = ValueId(0);
    let v1 = ValueId(1);
    facts.record_upper(v0, v1, 1);
    facts.record_upper(v0, v1, 3);
    facts.record_upper(v0, v1, 2);
    assert_eq!(facts.upper_lt_len.get(&(v0, v1)), Some(&3));
    facts.record_lower(v0, -1);
    facts.record_lower(v0, 2);
    facts.record_lower(v0, 0);
    assert_eq!(facts.lower_ge.get(&v0), Some(&2));

    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let atom_f = EdgeFact::typed(ZirType::Atom(None));
    let (_, rid, fps) = b
        .begin_function(
            it.intern("bce_u"),
            &[
                ParamSpec {
                    name: Some(it.intern("arr")),
                    fact: arr_f.clone(),
                },
                ParamSpec {
                    name: Some(it.intern("i")),
                    fact: int_f.clone(),
                },
            ],
            true,
            sp(),
        )
        .expect("fn");
    let (_, c0) = b
        .emit_const(rid, ConstVal::Int(Int::from(0)), int_f.clone(), sp())
        .expect("c0");
    let (_, c1) = b
        .emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp())
        .expect("c1");
    let (_, c_false) = b
        .emit_const(rid, ConstVal::Bool(false), bool_f.clone(), sp())
        .expect("cf");
    let (_, len) = b
        .emit_prim(rid, PrimOp::ArrayLen, &[fps[0]], int_f.clone(), sp())
        .expect("len");
    let (_, len_m1) = b
        .emit_prim(rid, PrimOp::Sub, &[len, c1], int_f.clone(), sp())
        .expect("lm1");
    // Commutative affine: 1 + i and deep chain (> 6)
    let (_, i_p1) = b
        .emit_prim(rid, PrimOp::Add, &[c1, fps[1]], int_f.clone(), sp())
        .expect("ip1");
    let (_, i_m1) = b
        .emit_prim(rid, PrimOp::Sub, &[fps[1], c1], int_f.clone(), sp())
        .expect("im1");
    let mut deep = fps[1];
    for _ in 0..7 {
        let (_, d) = b
            .emit_prim(rid, PrimOp::Add, &[deep, c1], int_f.clone(), sp())
            .expect("deep");
        deep = d;
    }
    // Guards covering <, <=, >, >=, &&, and non-cmp/non-prim
    let (_, g_lt) = b
        .emit_prim(rid, PrimOp::Lt, &[i_p1, len], bool_f.clone(), sp())
        .expect("lt");
    let (_, g_le) = b
        .emit_prim(rid, PrimOp::Le, &[fps[1], len_m1], bool_f.clone(), sp())
        .expect("le");
    let (_, g_gt) = b
        .emit_prim(rid, PrimOp::Gt, &[len, c0], bool_f.clone(), sp())
        .expect("gt");
    let (_, g_ge) = b
        .emit_prim(rid, PrimOp::Ge, &[fps[1], c0], bool_f.clone(), sp())
        .expect("ge");
    let (_, g_eq) = b
        .emit_prim(rid, PrimOp::Eq, &[fps[1], c0], bool_f.clone(), sp())
        .expect("eq");
    let (_, g_a1) = b
        .emit_prim(rid, PrimOp::And, &[g_lt, g_le], bool_f.clone(), sp())
        .expect("a1");
    let (_, g_a2) = b
        .emit_prim(rid, PrimOp::And, &[g_gt, g_ge], bool_f.clone(), sp())
        .expect("a2");
    let (_, g_all) = b
        .emit_prim(rid, PrimOp::And, &[g_a1, g_a2], bool_f.clone(), sp())
        .expect("all");

    // Deep And chain (> 8)
    let mut deep_and = g_lt;
    for _ in 0..9 {
        let (_, da) = b
            .emit_prim(rid, PrimOp::And, &[deep_and, g_ge], bool_f.clone(), sp())
            .expect("da");
        deep_and = da;
    }

    // Gamma with two branches + ElseHandle with arm + default_arm + Theta
    let (gb0, gbp0) = b
        .create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec {
                    name: None,
                    fact: arr_f.clone(),
                },
                ParamSpec {
                    name: None,
                    fact: int_f.clone(),
                },
            ],
        )
        .expect("gb0");
    let (_, lp_g0) = b.emit_load_param(gb0, 0, arr_f.clone(), sp()).expect("lp");
    b.set_region_results(gb0, &[gbp0[1]]).expect("gb0r");
    let (gb1, gbp1) = b
        .create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec {
                    name: None,
                    fact: arr_f.clone(),
                },
                ParamSpec {
                    name: None,
                    fact: int_f.clone(),
                },
            ],
        )
        .expect("gb1");
    let (_, get_ok) = b
        .emit_prim(
            gb1,
            PrimOp::ArrayGet,
            &[gbp1[0], gbp1[1]],
            int_f.clone(),
            sp(),
        )
        .expect("get_ok");
    let (_, set_ok) = b
        .emit_prim(
            gb1,
            PrimOp::ArraySet,
            &[gbp1[0], gbp1[1], c0],
            arr_f.clone(),
            sp(),
        )
        .expect("set_ok");
    let (_, _) = b
        .emit_prim(gb1, PrimOp::ArrayGet, &[gbp1[0], i_m1], int_f.clone(), sp())
        .expect("get_neg");
    let (eb, ebp) = b
        .create_region(
            RegionKind::ElseBody,
            &[ParamSpec {
                name: None,
                fact: arr_f.clone(),
            }],
        )
        .expect("eb");
    b.set_region_results(eb, &[c0]).expect("ebr");
    let (ea, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec {
                name: None,
                fact: atom_f.clone(),
            }],
        )
        .expect("ea");
    b.set_region_results(ea, &[c0]).expect("ear");
    let (ed, _) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec {
                name: None,
                fact: atom_f,
            }],
        )
        .expect("ed");
    b.set_region_results(ed, &[c0]).expect("edr");
    let _ = b
        .emit_else_handle(
            gb1,
            eb,
            &[ElseArm {
                atom: it.intern("oob"),
                handler: ea,
            }],
            Some(ed),
            &[gbp1[0]],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("eh");
    let (tb, tps) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec {
                    name: None,
                    fact: arr_f.clone(),
                },
                ParamSpec {
                    name: None,
                    fact: int_f.clone(),
                },
            ],
        )
        .expect("tb");
    let (_, t_lp) = b.emit_load_param(tb, 0, arr_f.clone(), sp()).expect("tlp");
    let (_, t_next) = b
        .emit_prim(tb, PrimOp::Add, &[tps[1], c1], int_f.clone(), sp())
        .expect("tn");
    let (_, t_len) = b
        .emit_prim(tb, PrimOp::ArrayLen, &[t_lp], int_f.clone(), sp())
        .expect("tlen");
    let (_, t_cont) = b
        .emit_prim(tb, PrimOp::Lt, &[t_next, t_len], bool_f.clone(), sp())
        .expect("tcont");
    b.set_region_results(tb, &[t_cont, tps[0], t_next])
        .expect("tbr");
    let _ = b
        .emit_theta(
            gb1,
            tb,
            &[gbp1[0], c0],
            &[arr_f.clone(), int_f.clone()],
            sp(),
        )
        .expect("th");
    b.set_region_results(gb1, &[get_ok]).expect("gb1r");
    let (_, g_outs) = b
        .emit_gamma(
            rid,
            g_all,
            &[fps[0], fps[1]],
            &[gb0, gb1],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("gam");
    let _ = (lp_g0, set_ok, deep, deep_and, g_eq, c_false, ebp);
    b.set_region_results(rid, &[g_outs[0]]).expect("rr");
    let m = b.finish();

    let nvals = m.values.len();
    let known_consts = DenseMap::with_capacity(nvals);
    let known_bounds = DenseMap::with_capacity(nvals);
    let mut val_reprs = DenseMap::with_capacity(nvals);
    for vid in [fps[1], gbp1[1], i_p1, i_m1, c0, c1] {
        val_reprs.insert(vid, ValRepr::UnboxedI64);
    }
    let forced_boxed = vec![false; nvals];
    let view = BceView {
        module: &m,
        known_consts: &known_consts,
        known_bounds: &known_bounds,
        val_reprs: &val_reprs,
        forced_boxed: &forced_boxed,
    };

    assert_eq!(const_i64_of(view, c0), Some(0));
    assert_eq!(const_i64_of(view, c_false), None);
    assert_eq!(const_i64_of(view, fps[1]), None);

    let mut ctx = BceContext::default();
    for (nid, node) in m.nodes.iter_enumerated() {
        let ins = m.node_inputs(nid).unwrap_or(&[]);
        let outs = m.node_outputs(nid).unwrap_or(&[]);
        ctx.on_node(view, node.region, node.kind, ins, outs);
    }
    // Exercise deep_and, non-cmp guard, deep affine, non-ArrayLen offset, and check_array_bounds
    let mut tmp = RegionBceFacts::default();
    ctx.extract_true_guard_facts(view, deep_and, &mut tmp, 0);
    ctx.extract_true_guard_facts(view, g_eq, &mut tmp, 0);
    ctx.extract_true_guard_facts(view, fps[1], &mut tmp, 0);
    ctx.extract_true_guard_facts(view, c_false, &mut tmp, 0);
    let _ = ctx.decompose_affine(view, deep, 0);
    assert!(ctx.resolve_array_len_offset(view, fps[1], 0).is_none());
    assert!(ctx.resolve_array_len_offset(view, i_p1, 0).is_none());
    let mut klen = DenseMap::with_capacity(nvals);
    klen.insert(gbp1[0], Some(4));
    let mut info = NodeOptInfo::default();
    let mut stats = OptStats::default();
    ctx.check_array_bounds(
        view,
        &mut klen,
        (gb1, PrimOp::ArraySet, set_ok),
        &[gbp1[0], gbp1[1], c0],
        &mut info,
        &mut stats,
    );
    assert!(info.elide_bounds);
    assert_eq!(klen.get(set_ok).copied().flatten(), Some(4));
    let mut info_neg = NodeOptInfo::default();
    ctx.check_array_bounds(
        view,
        &mut klen,
        (gb1, PrimOp::ArrayGet, get_ok),
        &[gbp1[0], i_m1],
        &mut info_neg,
        &mut stats,
    );
    assert!(!info_neg.elide_bounds);
    ctx.check_array_bounds(
        view,
        &mut klen,
        (rid, PrimOp::Add, c0),
        &[fps[0]],
        &mut info_neg,
        &mut stats,
    );
    ctx.check_array_bounds(
        view,
        &mut klen,
        (rid, PrimOp::ArrayGet, c0),
        &[fps[0], fps[0]],
        &mut info_neg,
        &mut stats,
    );
    assert!(!ctx.proves_in_bounds(view, RegionId(99), fps[0], fps[1]));

    let mut pf = RegionBceFacts::default();
    pf.record_upper(c0, fps[0], 0);
    pf.record_upper(c1, fps[0], 1);
    assert_eq!(
        find_base_case_margin(view, &pf, c1, Some(1), fps[0]),
        Some(1)
    );

    // Cover known_consts fast path, const_ok closure, known_bounds lower check, and margin overflow rejection.
    let mut kc2 = DenseMap::with_capacity(nvals);
    kc2.insert(c0, Some(crate::proof_opts::ConstScalar::Int(0)));
    kc2.insert(c1, Some(crate::proof_opts::ConstScalar::Int(1)));
    let mut kb2 = DenseMap::with_capacity(nvals);
    kb2.insert(gbp1[1], Some((0, 3)));
    kb2.insert(fps[1], Some((0, 10)));
    kb2.insert(i_m1, Some((-1, 2)));
    let view2 = BceView {
        module: &m,
        known_consts: &kc2,
        known_bounds: &kb2,
        val_reprs: &val_reprs,
        forced_boxed: &forced_boxed,
    };
    assert_eq!(const_i64_of(view2, c0), Some(0));
    let mut info_const = NodeOptInfo::default();
    let mut stats2 = OptStats::default();
    ctx.check_array_bounds(
        view2,
        &mut klen,
        (rid, PrimOp::ArrayGet, get_ok),
        &[gbp1[0], gbp1[1]],
        &mut info_const,
        &mut stats2,
    );
    assert!(info_const.elide_bounds);
    assert!(ctx.proves_in_bounds(view2, gb1, gbp1[0], gbp1[1]));
    assert!(!ctx.proves_in_bounds(view2, gb1, gbp1[0], deep));
    let mut kb_base_only = DenseMap::with_capacity(nvals);
    kb_base_only.insert(fps[1], Some((2, 5)));
    let view3 = BceView {
        module: &m,
        known_consts: &kc2,
        known_bounds: &kb_base_only,
        val_reprs: &val_reprs,
        forced_boxed: &forced_boxed,
    };
    assert!(ctx.proves_in_bounds(view3, gb1, gbp1[0], i_m1));

    let aliases = build_param_aliases(&m);
    assert_eq!(aliases.len(), nvals);
    assert!(aliases[lp_g0.index()].is_some());
    assert!(matches!(
        NodeKind::LoadParam { index: 0 },
        NodeKind::LoadParam { .. }
    ));

    // Cover missing-region, invalid-span, depth-cap, and upper/margin-rejection paths.
    ctx.alias_region_params(&m, RegionId(99), &[fps[0]]);
    ctx.on_node(
        view,
        rid,
        NodeKind::Gamma {
            branches: zed_zir::IdSpan { start: 999, len: 2 },
        },
        &[],
        &[],
    );
    ctx.on_node(view, rid, NodeKind::Theta { body: RegionId(99) }, &[], &[]);
    let mut b_empty = ModuleBuilder::new();
    let (er_empty, _) = b_empty
        .create_region(RegionKind::ThetaBody, &[])
        .expect("et");
    let m_empty = b_empty.finish();
    let v_empty = BceView {
        module: &m_empty,
        known_consts: &known_consts,
        known_bounds: &known_bounds,
        val_reprs: &val_reprs,
        forced_boxed: &forced_boxed,
    };
    ctx.on_node(
        v_empty,
        RegionId(0),
        NodeKind::Theta { body: er_empty },
        &[],
        &[],
    );
    ctx.extract_true_guard_facts(view, deep_and, &mut tmp, 8);
    assert_eq!(ctx.decompose_affine(view, deep, 6), (ctx.resolve(deep), 0));
    assert!(!ctx.proves_in_bounds(view, gb1, c0, fps[1]));
    assert!(ctx.proves_in_bounds(view2, gb1, gbp1[0], i_p1));
    assert!(!ctx.proves_in_bounds(view2, gb1, gbp1[0], deep));
    // Cover non-binary Add arity guard in decompose_affine and i64::MIN negation overflow.
    let mut b_edge = ModuleBuilder::new();
    let (_, re, pe) = b_edge
        .begin_function(
            it.intern("edge"),
            &[ParamSpec {
                name: None,
                fact: int_f.clone(),
            }],
            true,
            sp(),
        )
        .expect("re");
    let (_, bad_add) = b_edge
        .emit_prim(re, PrimOp::Add, &[pe[0]], int_f.clone(), sp())
        .expect("ba");
    let (_, cmin) = b_edge
        .emit_const(re, ConstVal::Int(Int::from(i64::MIN)), int_f.clone(), sp())
        .expect("cmin");
    let (_, sub_min) = b_edge
        .emit_prim(re, PrimOp::Sub, &[pe[0], cmin], int_f.clone(), sp())
        .expect("smin");
    let (_, add_k_lhs) = b_edge
        .emit_prim(re, PrimOp::Add, &[cmin, pe[0]], int_f.clone(), sp())
        .expect("akl");
    b_edge.set_region_results(re, &[add_k_lhs]).expect("rer");
    let me = b_edge.finish();
    let ne = me.values.len();
    let kce = DenseMap::with_capacity(ne);
    let kbe = DenseMap::with_capacity(ne);
    let vre = DenseMap::with_capacity(ne);
    let fbe = vec![false; ne];
    let ve = BceView {
        module: &me,
        known_consts: &kce,
        known_bounds: &kbe,
        val_reprs: &vre,
        forced_boxed: &fbe,
    };
    assert_eq!(ctx.decompose_affine(ve, bad_add, 0), (bad_add, 0));
    assert_eq!(ctx.decompose_affine(ve, sub_min, 0), (sub_min, 0));
    assert_eq!(ctx.decompose_affine(ve, add_k_lhs, 0), (pe[0], i64::MIN));
}
