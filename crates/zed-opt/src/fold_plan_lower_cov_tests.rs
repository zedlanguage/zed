use super::*;
use zed_intern::Interner;
use zed_zir::{ModuleBuilder, ParamSpec, RegionKind};

fn build_theta_module(
    elem_ty: ZirType,
    comb_op: PrimOp,
    guard_kind: u8,
    swap_inc: bool,
    swap_comb: bool,
    bad_cont: bool,
) -> (ZirModule, RegionId, ValueId, ValueId) {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let elem_f = EdgeFact::typed(elem_ty.clone());
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(elem_ty.clone())));

    let mut b = ModuleBuilder::new();
    let (fid, rid, params) = b
        .begin_function(
            interner.intern("f"),
            &[
                ParamSpec::new(arr_f),
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(EdgeFact::typed(ZirType::Str)),
            ],
            true,
            sp,
        )
        .expect("fn");
    let arr = params[0];
    let (_, len_v) = b
        .emit_prim(rid, PrimOp::ArrayLen, &[arr], int_f.clone(), sp)
        .expect("len");
    let (_, zero_v) = b
        .emit_const(rid, ConstVal::Int(Int::from(0_i64)), int_f.clone(), sp)
        .expect("zero");
    let init_val = match elem_ty {
        ZirType::F64 => {
            b.emit_const(
                rid,
                ConstVal::F64(zed_num::CanonF64::new(0.0)),
                elem_f.clone(),
                sp,
            )
            .expect("f0")
            .1
        }
        ZirType::Bool => {
            b.emit_const(rid, ConstVal::Bool(true), elem_f.clone(), sp)
                .expect("b0")
                .1
        }
        _ => zero_v,
    };

    // Guard condition & branches.
    let (pred, use_b0) = match guard_kind {
        0 => (
            b.emit_prim(rid, PrimOp::Ne, &[len_v, zero_v], bool_f.clone(), sp)
                .expect("ne")
                .1,
            false,
        ),
        1 => (
            b.emit_prim(rid, PrimOp::Eq, &[zero_v, len_v], bool_f.clone(), sp)
                .expect("eq")
                .1,
            true,
        ),
        _ => (params[1], false),
    };

    let (b_empty, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("be");
    b.set_region_results(b_empty, &[init_val]).expect("be res");

    let (b_loop, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("bl");
    let (th_body, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(elem_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
        )
        .expect("th");
    let (_, one_v) = b
        .emit_const(th_body, ConstVal::Int(Int::from(1_i64)), int_f.clone(), sp)
        .expect("one");
    let inc_args = if swap_inc {
        [one_v, tp[1]]
    } else {
        [tp[1], one_v]
    };
    let (_, next_idx) = b
        .emit_prim(th_body, PrimOp::Add, &inc_args, int_f.clone(), sp)
        .expect("inc");
    let (_, elem) = b
        .emit_prim(th_body, PrimOp::ArrayGet, &[arr, tp[1]], elem_f.clone(), sp)
        .expect("get");
    let comb_args = if swap_comb {
        [elem, tp[0]]
    } else {
        [tp[0], elem]
    };
    let (_, next_acc) = b
        .emit_prim(th_body, comb_op, &comb_args, elem_f.clone(), sp)
        .expect("comb");
    let cont_op = if bad_cont { PrimOp::Le } else { PrimOp::Lt };
    let (_, cont) = b
        .emit_prim(th_body, cont_op, &[next_idx, len_v], bool_f.clone(), sp)
        .expect("cont");
    b.set_region_results(th_body, &[cont, next_acc, next_idx])
        .expect("th res");
    let (_, th_out) = b
        .emit_theta(
            b_loop,
            th_body,
            &[init_val, zero_v],
            &[elem_f.clone(), int_f],
            sp,
        )
        .expect("theta");
    b.set_region_results(b_loop, &[th_out[0]]).expect("bl res");

    let branches = if guard_kind == 3 {
        let (b_extra, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("b3");
        b.set_region_results(b_extra, &[init_val]).expect("b3 res");
        vec![b_empty, b_loop, b_extra]
    } else if use_b0 {
        vec![b_loop, b_empty]
    } else {
        vec![b_empty, b_loop]
    };
    let (_, g_out) = b
        .emit_gamma(rid, pred, &[], &branches, &[elem_f], sp)
        .expect("gamma");
    b.set_region_results(rid, &g_out).expect("fn res");
    b.set_entry(fid);
    (b.finish(), b_loop, len_v, params[2])
}

#[test]
fn fold_plan_lower_guard_theta_and_carrier_edges() {
    // 1. `len != 0` guard + swapped `1 + idx` + swapped `elem + acc` -> rewrites to ParFold!
    let (mut m_ne, _, _, _) = build_theta_module(ZirType::Int, PrimOp::Add, 0, true, true, false);
    let rep_ne = apply_fold_plans(&mut m_ne, Determinism::BitIdentical).expect("ne");
    assert_eq!(rep_ne.rewritten_thetas, 1);

    // 2. `0 == len` guard (theta in branch 0) -> rewrites to ParFold!
    let (mut m_eq, _, _, _) = build_theta_module(ZirType::Int, PrimOp::Add, 1, false, false, false);
    let rep_eq = apply_fold_plans(&mut m_eq, Determinism::BitIdentical).expect("eq");
    assert_eq!(rep_eq.rewritten_thetas, 1);

    // 3. F64 carrier (rejected at L226), bad cont `Le` (rejected at L383).
    let (mut m_f64, _, _, _) =
        build_theta_module(ZirType::F64, PrimOp::Add, 0, false, false, false);
    assert_eq!(
        apply_fold_plans(&mut m_f64, Determinism::Nondeterministic)
            .expect("f64")
            .rewritten_thetas,
        0
    );
    let (mut m_le, _, _, _) = build_theta_module(ZirType::Int, PrimOp::Add, 0, false, false, true);
    assert_eq!(
        apply_fold_plans(&mut m_le, Determinism::BitIdentical)
            .expect("le")
            .rewritten_thetas,
        0
    );

    // 4. Region-param predicate (L417) and 3-branch Gamma (L423).
    let (m_rp, b_rp, len_rp, str_vid) =
        build_theta_module(ZirType::Int, PrimOp::Add, 2, false, false, false);
    let idx_rp = ModuleIndex::build(&m_rp);
    assert!(!theta_region_guards_non_empty(&m_rp, &idx_rp, b_rp, len_rp));
    let (m_3b, b_3b, len_3b, _) =
        build_theta_module(ZirType::Int, PrimOp::Add, 3, false, false, false);
    let idx_3b = ModuleIndex::build(&m_3b);
    assert!(!theta_region_guards_non_empty(&m_3b, &idx_3b, b_3b, len_3b));

    // 5. Direct edge helpers: value_defined_in_region(OOB), const_i64(non-int), infer_par_fold_carrier, fact_or_unknown.
    assert!(!value_defined_in_region(&m_rp, ValueId(99_999), b_rp));
    assert_eq!(fact_or_unknown(&m_rp, ValueId(99_999)).ty, ZirType::Unknown);
    assert_eq!(
        infer_par_fold_carrier(&m_rp, str_vid, ValueId(99_999)),
        None
    );

    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let union_str = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Atom(Some(interner.intern("empty"))),
        ZirType::Str,
    ]));
    let (fid, rid, ps) = b
        .begin_function(
            interner.intern("g"),
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Str)),
                ParamSpec::new(union_str),
            ],
            true,
            sp,
        )
        .expect("g");
    let (_, c_bool) = b
        .emit_const(
            rid,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("cb");
    b.set_region_results(rid, &[c_bool]).expect("g res");
    b.set_entry(fid);
    let mg = b.finish();
    let idx_g = ModuleIndex::build(&mg);
    assert_eq!(const_i64(&mg, &idx_g, c_bool), None);
    assert_eq!(infer_par_fold_carrier(&mg, ps[0], ps[1]), None);

    // 6. Direct rejection paths in `try_rewrite_theta_to_par_fold`, `match_array_reduce_theta`, and `match_lt_array_len`.
    let min_plan = FoldPlan::new(
        MonoidOp::Min,
        FoldCarrier::Int,
        PolicyRequest::Explicit(FoldPolicy::CanonicalTree),
        Determinism::BitIdentical,
    )
    .expect("min plan");
    let mut m_mut = m_rp.clone();
    let idx_mut = ModuleIndex::build(&m_mut);
    let mut batch_mut = RewriteBatch::new(&m_mut, usize::MAX);
    let z_dig = zed_hash::Digest::from_bytes([0u8; 32]);
    let fake_ef_min = ExtractedFold {
        theta: NodeId(0),
        slot: 0,
        init: ps[0],
        update: NodeId(0),
        plan: min_plan,
        digest: z_dig,
    };
    assert!(!try_rewrite_theta_to_par_fold(
        &mut m_mut,
        &idx_mut,
        &[],
        &mut batch_mut,
        &fake_ef_min
    ));
    let add_plan = FoldPlan::new(
        MonoidOp::Add,
        FoldCarrier::Int,
        PolicyRequest::Explicit(FoldPolicy::CanonicalTree),
        Determinism::BitIdentical,
    )
    .expect("add plan");
    // Non-Theta node -> L296 None; missing node -> L294 None.
    let fake_ef_non_theta = ExtractedFold {
        theta: NodeId(0),
        slot: 0,
        init: ps[0],
        update: NodeId(0),
        plan: add_plan,
        digest: z_dig,
    };
    assert!(match_array_reduce_theta(&m_rp, &idx_rp, &fake_ef_non_theta).is_none());
    let fake_ef_oob = ExtractedFold {
        theta: NodeId(99_999),
        slot: 0,
        init: ps[0],
        update: NodeId(0),
        plan: add_plan,
        digest: z_dig,
    };
    assert!(match_array_reduce_theta(&m_rp, &idx_rp, &fake_ef_oob).is_none());

    // Build malformed Theta modules hitting update-arity (L337), region-param elem (L339),
    // 1-arg elem producer (L342), non-ArrayGet elem (L357), and match_lt_array_len (L371, L373, L381, L383).
    for variant in 0u8..5 {
        let mut bi = Interner::new();
        let mut bb = ModuleBuilder::new();
        let int_f = EdgeFact::typed(ZirType::Int);
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
        let (f_id, r_id, p_id) = bb
            .begin_function(
                bi.intern("t"),
                &[ParamSpec::new(arr_f), ParamSpec::new(int_f.clone())],
                true,
                sp,
            )
            .expect("t");
        let (_, z0) = bb
            .emit_const(r_id, ConstVal::Int(Int::from(0_i64)), int_f.clone(), sp)
            .expect("z0");
        let (_, len_v) = bb
            .emit_prim(r_id, PrimOp::ArrayLen, &[p_id[0]], int_f.clone(), sp)
            .expect("len");
        let (tb, tp) = bb
            .create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
            )
            .expect("tb");
        let (_, one) = bb
            .emit_const(tb, ConstVal::Int(Int::from(1_i64)), int_f.clone(), sp)
            .expect("one");
        let (_, next_i) = bb
            .emit_prim(tb, PrimOp::Add, &[tp[1], one], int_f.clone(), sp)
            .expect("ni");
        let (upd_nid, next_a) = match variant {
            0 => bb
                .emit_prim(tb, PrimOp::Neg, &[tp[0]], int_f.clone(), sp)
                .expect("neg"),
            1 => bb
                .emit_prim(tb, PrimOp::Add, &[tp[0], p_id[1]], int_f.clone(), sp)
                .expect("rp"),
            2 => {
                let (_, e_neg) = bb
                    .emit_prim(tb, PrimOp::Neg, &[tp[1]], int_f.clone(), sp)
                    .expect("en");
                bb.emit_prim(tb, PrimOp::Add, &[tp[0], e_neg], int_f.clone(), sp)
                    .expect("a2")
            }
            3 => {
                let (_, e_sub) = bb
                    .emit_prim(tb, PrimOp::Sub, &[tp[1], one], int_f.clone(), sp)
                    .expect("es");
                bb.emit_prim(tb, PrimOp::Add, &[tp[0], e_sub], int_f.clone(), sp)
                    .expect("a3")
            }
            _ => {
                let (_, e_get) = bb
                    .emit_prim(tb, PrimOp::ArrayGet, &[p_id[0], tp[1]], int_f.clone(), sp)
                    .expect("eg");
                bb.emit_prim(tb, PrimOp::Add, &[tp[0], e_get], int_f.clone(), sp)
                    .expect("a4")
            }
        };
        let (_, cont) = if variant == 4 {
            bb.emit_prim(tb, PrimOp::Lt, &[next_i, p_id[1]], bool_f, sp)
                .expect("lt_rp")
        } else {
            bb.emit_prim(tb, PrimOp::Lt, &[next_i, len_v], bool_f, sp)
                .expect("lt")
        };
        bb.set_region_results(tb, &[cont, next_a, next_i])
            .expect("tres");
        let (th_nid, th_out) = bb
            .emit_theta(r_id, tb, &[z0, z0], &[int_f.clone(), int_f], sp)
            .expect("th");
        bb.set_region_results(r_id, &[th_out[0]]).expect("fres");
        bb.set_entry(f_id);
        let mm = bb.finish();
        let ii = ModuleIndex::build(&mm);
        let ef = ExtractedFold {
            theta: th_nid,
            slot: 0,
            init: z0,
            update: upd_nid,
            plan: add_plan,
            digest: z_dig,
        };
        assert!(match_array_reduce_theta(&mm, &ii, &ef).is_none());
        // Also directly hit match_lt_array_len with region-param cont (L371) & 1-arg cont (L373).
        assert!(match_lt_array_len(&mm, &ii, tb, p_id[1], next_i, p_id[0]).is_none());
        if variant == 0 {
            assert!(match_lt_array_len(&mm, &ii, tb, next_a, next_i, p_id[0]).is_none());
        }
    }

    // 7. Extra targeted region closures for `fold_plan_lower.rs`:
    //    - L155 (`ParFold` combiner opcode out of range, `op = 99`),
    //    - L231 (`prim_op_of(MonoidOp::Add, FoldCarrier::Bool) -> None` with `init_is_identity = false`),
    //    - L303 (Theta pointing to missing `RegionId(999)`),
    //    - L334 (`ef.update = NodeId(99_999)` missing inputs),
    //    - L419 (3-branch Gamma in parent region guarding theta -> `brs.len() != 2`).
    {
        let mut bi = Interner::new();
        let mut bb = ModuleBuilder::new();
        let int_f = EdgeFact::typed(ZirType::Int);
        let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
        let (f_id, r_id, p_id) = bb
            .begin_function(bi.intern("bad_pf"), &[ParamSpec::new(arr_f)], true, sp)
            .expect("fn");
        let bad_flags = ParFoldFlags {
            op: 15,
            policy: zed_zir::par_fold_flags::policy::CANONICAL_TREE,
            carrier: zed_zir::par_fold_flags::carrier::INT,
            empty_returns_atom: false,
        };
        let (_, flags_v) = bb
            .emit_const(
                r_id,
                ConstVal::Int(Int::from(bad_flags.encode())),
                int_f.clone(),
                sp,
            )
            .expect("fl");
        let (_, out_v) = bb
            .emit_prim(r_id, PrimOp::ParFold, &[p_id[0], flags_v], int_f, sp)
            .expect("pf");
        bb.set_region_results(r_id, &[out_v]).expect("res");
        bb.set_entry(f_id);
        let mut bad_m = bb.finish();
        assert!(apply_fold_plans(&mut bad_m, Determinism::BitIdentical).is_err());
    }
    // L231 (`prim_op_of` None when `init_is_identity = false` + incompatible op/carrier):
    let mut bad_prim_plan = FoldPlan::new(
        MonoidOp::And,
        FoldCarrier::Bool,
        PolicyRequest::Explicit(FoldPolicy::CanonicalTree),
        Determinism::BitIdentical,
    )
    .expect("bool plan");
    bad_prim_plan.spec.op = MonoidOp::Add;
    bad_prim_plan.init_is_identity = false;
    let fake_ef_bad_prim = ExtractedFold {
        theta: NodeId(0),
        slot: 0,
        init: ps[0],
        update: NodeId(0),
        plan: bad_prim_plan,
        digest: z_dig,
    };
    let mut batch_bp = RewriteBatch::new(&m_rp, 64);
    assert!(!try_rewrite_theta_to_par_fold(
        &mut m_rp.clone(),
        &idx_rp,
        &[],
        &mut batch_bp,
        &fake_ef_bad_prim
    ));
    // L303 (missing theta body RegionId(999)) + L334 (missing ef.update NodeId(99_999)) + L419 (3-branch Gamma).
    {
        let mut bi = Interner::new();
        let mut bb = ModuleBuilder::new();
        let int_f = EdgeFact::typed(ZirType::Int);
        let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
        let (f_id, r_id, p_id) = bb
            .begin_function(bi.intern("g3"), &[ParamSpec::new(arr_f)], true, sp)
            .expect("g3");
        let (_, z0) = bb
            .emit_const(r_id, ConstVal::Int(Int::from(0_i64)), int_f.clone(), sp)
            .expect("z0");
        let (_, len_v) = bb
            .emit_prim(r_id, PrimOp::ArrayLen, &[p_id[0]], int_f.clone(), sp)
            .expect("len");
        let (b0, _) = bb.create_region(RegionKind::GammaBranch, &[]).expect("b0");
        let (_, c0) = bb
            .emit_const(b0, ConstVal::Int(Int::from(0_i64)), int_f.clone(), sp)
            .expect("c0");
        bb.set_region_results(b0, &[c0]).expect("r0");
        let (b1, _) = bb.create_region(RegionKind::GammaBranch, &[]).expect("b1");
        let (tb, tp) = bb
            .create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
            )
            .expect("tb");
        let (_, one) = bb
            .emit_const(tb, ConstVal::Int(Int::from(1_i64)), int_f.clone(), sp)
            .expect("one");
        let (_, ni) = bb
            .emit_prim(tb, PrimOp::Add, &[tp[1], one], int_f.clone(), sp)
            .expect("ni");
        let (_, cont) = bb
            .emit_prim(
                tb,
                PrimOp::Lt,
                &[ni, len_v],
                EdgeFact::typed(ZirType::Bool),
                sp,
            )
            .expect("lt");
        bb.set_region_results(tb, &[cont, tp[0], ni]).expect("tbr");
        let (th_nid, th_out) = bb
            .emit_theta(b1, tb, &[z0, z0], &[int_f.clone(), int_f.clone()], sp)
            .expect("th");
        bb.set_region_results(b1, &[th_out[0]]).expect("r1");
        let (b2, _) = bb.create_region(RegionKind::GammaBranch, &[]).expect("b2");
        let (_, c2) = bb
            .emit_const(b2, ConstVal::Int(Int::from(2_i64)), int_f.clone(), sp)
            .expect("c2");
        bb.set_region_results(b2, &[c2]).expect("r2");
        let (_, g_out) = bb
            .emit_gamma(r_id, len_v, &[], &[b0, b1, b2], &[int_f], sp)
            .expect("gm");
        bb.set_region_results(r_id, &[g_out[0]]).expect("fr");
        bb.set_entry(f_id);
        let mut gm = bb.finish();
        let gi = ModuleIndex::build(&gm);
        // L419: 3-branch Gamma returns false in `theta_region_guards_non_empty`!
        assert!(!theta_region_guards_non_empty(&gm, &gi, b1, len_v));
        // L334: `ef.update = NodeId(99_999)` returns None in `match_array_reduce_theta`!
        let ef_bad_upd = ExtractedFold {
            theta: th_nid,
            slot: 0,
            init: z0,
            update: NodeId(99_999),
            plan: add_plan,
            digest: z_dig,
        };
        assert!(match_array_reduce_theta(&gm, &gi, &ef_bad_upd).is_none());
        // L303: mutate theta body to missing `RegionId(999)` -> returns None!
        if let Some(tn) = gm.nodes.get_mut(th_nid) {
            tn.kind = NodeKind::Theta {
                body: zed_zir::RegionId(999),
            };
        }
        assert!(match_array_reduce_theta(&gm, &gi, &ef_bad_upd).is_none());
    }
}
