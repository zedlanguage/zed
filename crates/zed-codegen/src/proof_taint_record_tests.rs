//! Targeted adversarial soundness & coverage tests for per-field record atom taint
//! (`crates/zed-codegen/src/proof_taint_record.rs`).

#![forbid(unsafe_code)]

use super::*;
use crate::proof_fold::region_preorder;
use crate::proof_taint::analyze_taint_and_calls;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder,
    ModuleRcPlan, NodeKind, ParamSpec, PrimOp, RegionKind, ZirType,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn i64_f() -> EdgeFact {
    let iv = IntInterval::closed(Int::from(0), Int::from(100));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}

fn f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}

fn rec_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Record(Vec::new()))
}

fn atom_union_f(sym: SymId) -> EdgeFact {
    EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(sym))]))
}

#[test]
fn record_field_taint_struct_and_table_edge_cases() {
    let mut ft = RecordFieldTaint::default();
    assert_eq!(ft.field_bits(SymId(1)), 0);
    assert_eq!(ft.nested_bits(SymId(1)), 0);
    assert_eq!(ft.union_all(), 0);

    // Direct field insert + idempotence
    assert!(ft.insert_field(SymId(1), 0b10));
    assert!(!ft.insert_field(SymId(1), 0b10));
    assert!(ft.insert_field(SymId(1), 0b01));
    assert_eq!(ft.field_bits(SymId(1)), 0b11);
    assert_eq!(ft.union_all(), 0b11);

    // Nested insert + merge_from skipping overwritten field
    assert!(ft.insert_nested(SymId(2), 0b100));
    assert!(!ft.insert_nested(SymId(2), 0b100));
    assert_eq!(ft.nested_bits(SymId(2)), 0b100);
    assert_eq!(ft.union_all(), 0b111);

    let mut cleared = RecordFieldTaint::default();
    assert!(cleared.merge_from(&ft, Some(SymId(1))));
    assert_eq!(cleared.field_bits(SymId(1)), 0);
    assert_eq!(cleared.nested_bits(SymId(2)), 0b100);

    // Overflow > MAX_TRACKED_FIELDS collapses to all_fields (fail-closed)
    let mut big = RecordFieldTaint::default();
    for i in 0..40u32 {
        big.insert_field(SymId(100 + i), 1);
        big.insert_nested(SymId(200 + i), 2);
    }
    assert_eq!(big.all_fields, 3);
    assert_eq!(big.field_bits(SymId(9999)), 3);
    assert!(!big.insert_field(SymId(500), 1));
    assert!(!big.insert_nested(SymId(501), 2));

    let mut dst = RecordFieldTaint::default();
    assert!(dst.merge_from(&big, None));
    assert!(!dst.merge_from(&big, None));

    // Table OOB guards + valid worklist queueing
    let mut tbl = FieldTaintTable::new(1);
    let mut work = Vec::new();
    tbl.mark_field(ValueId(99), SymId(1), 1, &mut work);
    tbl.mark_nested(ValueId(99), SymId(1), 1, &mut work);
    tbl.mark_all(ValueId(99), 1, &mut work);
    tbl.merge_into(ValueId(99), &ft, None, &mut work);
    assert!(tbl.get(ValueId(99)).is_none());
    assert!(work.is_empty());

    tbl.mark_field(ValueId(0), SymId(1), 1, &mut work);
    assert_eq!(work, vec![ValueId(0)]);
    tbl.mark_field(ValueId(0), SymId(1), 1, &mut work);
    assert_eq!(work.len(), 1);
    tbl.mark_nested(ValueId(0), SymId(2), 2, &mut work);
    assert_eq!(work.len(), 2);
}

#[test]
fn record_make_and_with_preserve_clean_fields_and_taint_bad_fields() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let k_status = intr.intern("status");
    let k_px = intr.intern("px");
    let k_cnt = intr.intern("cnt");
    let err_sym = intr.intern("err");

    let (_, r_fn, p) = b.begin_function(
        intr.intern("rec_mixed"),
        &[
            ParamSpec::new(atom_union_f(err_sym)),
            ParamSpec::new(f64_f()),
            ParamSpec::new(i64_f()),
        ],
        true,
        sp(),
    )?;
    let (_, c_st) = b.emit_const(r_fn, ConstVal::Atom(k_status), i64_f(), sp())?;
    let (_, c_px) = b.emit_const(r_fn, ConstVal::Atom(k_px), i64_f(), sp())?;
    let (_, c_cnt) = b.emit_const(r_fn, ConstVal::Atom(k_cnt), i64_f(), sp())?;
    let (_, c_err) = b.emit_const(r_fn, ConstVal::Atom(err_sym), atom_union_f(err_sym), sp())?;
    let (_, r1) = b.emit_prim(
        r_fn,
        PrimOp::RecordMake,
        &[c_st, c_err, c_px, p[1], c_cnt, p[2]],
        rec_f(),
        sp(),
    )?;
    let (_, g_st) = b.emit_prim(
        r_fn,
        PrimOp::RecordGet(k_status),
        &[r1],
        atom_union_f(err_sym),
        sp(),
    )?;
    let (_, g_px) = b.emit_prim(r_fn, PrimOp::RecordGet(k_px), &[r1], f64_f(), sp())?;
    let (_, g_cnt) = b.emit_prim(r_fn, PrimOp::RecordGet(k_cnt), &[r1], i64_f(), sp())?;

    // RecordWith overwriting tainted status with clean int -> cleared!
    let (_, r2) = b.emit_prim(
        r_fn,
        PrimOp::RecordWith(k_status),
        &[r1, p[2]],
        rec_f(),
        sp(),
    )?;
    let (_, g2_st) = b.emit_prim(r_fn, PrimOp::RecordGet(k_status), &[r2], i64_f(), sp())?;

    // RecordWith overwriting clean cnt with tainted atom -> tainted, while px stays clean!
    let (_, r3) = b.emit_prim(r_fn, PrimOp::RecordWith(k_cnt), &[r1, p[0]], rec_f(), sp())?;
    let (_, g3_cnt) = b.emit_prim(
        r_fn,
        PrimOp::RecordGet(k_cnt),
        &[r3],
        atom_union_f(err_sym),
        sp(),
    )?;
    let (_, g3_px) = b.emit_prim(r_fn, PrimOp::RecordGet(k_px), &[r3], f64_f(), sp())?;

    b.set_region_results(r_fn, &[g_px])?;
    let m = b.finish();
    let ta = analyze_taint_and_calls(&m, &ModuleRcPlan::default(), &region_preorder(&m));

    assert!(ta.forced_boxed[g_st.index()], "tainted status must box");
    assert!(!ta.forced_boxed[g_px.index()], "clean px must unbox");
    assert!(!ta.forced_boxed[g_cnt.index()], "clean cnt must unbox");
    assert!(
        !ta.forced_boxed[g2_st.index()],
        "overwritten status with clean int must unbox"
    );
    assert!(
        ta.forced_boxed[g3_cnt.index()],
        "overwritten cnt with tainted val must box"
    );
    assert!(
        !ta.forced_boxed[g3_px.index()],
        "untouched px after RecordWith must stay unboxed"
    );
    Ok(())
}

#[test]
fn nested_record_and_control_flow_propagation_are_sound() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let k_bad = intr.intern("bad");
    let k_ok = intr.intern("ok");
    let k_sub = intr.intern("sub");
    let err_sym = intr.intern("err");

    // Helper function taking a record and returning its `.ok` and `.bad`
    let (f_id, r_id, fp) = b.begin_function(
        intr.intern("id_rec"),
        &[ParamSpec::new(rec_f())],
        false,
        sp(),
    )?;
    b.set_region_results(r_id, &[fp[0]])?;

    let (_, r_main, p) = b.begin_function(
        intr.intern("nested_cf"),
        &[
            ParamSpec::new(atom_union_f(err_sym)),
            ParamSpec::new(i64_f()),
            ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
        ],
        true,
        sp(),
    )?;
    let (_, c_bad) = b.emit_const(r_main, ConstVal::Atom(k_bad), i64_f(), sp())?;
    let (_, c_ok) = b.emit_const(r_main, ConstVal::Atom(k_ok), i64_f(), sp())?;
    let (_, c_sub) = b.emit_const(r_main, ConstVal::Atom(k_sub), i64_f(), sp())?;
    let (_, c_err) = b.emit_const(r_main, ConstVal::Atom(err_sym), atom_union_f(err_sym), sp())?;
    let (_, inner) = b.emit_prim(
        r_main,
        PrimOp::RecordMake,
        &[c_bad, c_err, c_ok, p[1]],
        rec_f(),
        sp(),
    )?;
    let (_, outer) = b.emit_prim(
        r_main,
        PrimOp::RecordMake,
        &[c_sub, inner, c_ok, p[1]],
        rec_f(),
        sp(),
    )?;

    // Pass outer through Gamma
    let (r_t, gt_p) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(rec_f())])?;
    b.set_region_results(r_t, &[gt_p[0]])?;
    let (r_f, gf_p) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(rec_f())])?;
    b.set_region_results(r_f, &[gf_p[0]])?;
    let (_, g_out) = b.emit_gamma(r_main, p[2], &[outer], &[r_f, r_t], &[rec_f()], sp())?;

    // Pass through Direct Apply
    let (_, app_out) = b.emit_apply(
        r_main,
        ApplyTarget::Direct(f_id),
        &[g_out[0]],
        &[rec_f()],
        sp(),
    )?;

    // Pass through ElseHandle body
    let (r_eb, eb_p) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(rec_f())])?;
    b.set_region_results(r_eb, &[eb_p[0]])?;
    let (r_eh, eh_p) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(rec_f())])?;
    b.set_region_results(r_eh, &[eh_p[0]])?;
    let (_, e_out) = b.emit_else_handle(
        r_main,
        r_eb,
        &[ElseArm {
            atom: err_sym,
            handler: r_eh,
        }],
        None,
        &[app_out[0]],
        &[rec_f()],
        sp(),
    )?;

    let (_, sub_v) = b.emit_prim(r_main, PrimOp::RecordGet(k_sub), &[e_out[0]], rec_f(), sp())?;
    let (_, out_ok) = b.emit_prim(r_main, PrimOp::RecordGet(k_ok), &[e_out[0]], i64_f(), sp())?;
    let (_, sub_ok) = b.emit_prim(r_main, PrimOp::RecordGet(k_ok), &[sub_v], i64_f(), sp())?;
    let (_, sub_bad) = b.emit_prim(
        r_main,
        PrimOp::RecordGet(k_bad),
        &[sub_v],
        atom_union_f(err_sym),
        sp(),
    )?;

    // Fail-closed escape: putting inner into ArrayMake must box array!
    let (_, arr_esc) = b.emit_prim(
        r_main,
        PrimOp::ArrayMake,
        &[inner],
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Record(Vec::new())))),
        sp(),
    )?;

    b.set_region_results(r_main, &[out_ok])?;
    let m = b.finish();
    let ta = analyze_taint_and_calls(&m, &ModuleRcPlan::default(), &region_preorder(&m));

    assert!(!ta.forced_boxed[out_ok.index()], "outer.ok stays unboxed");
    assert!(
        ta.forced_boxed[sub_ok.index()],
        "nested record extraction fails closed across nested fields"
    );
    assert!(ta.forced_boxed[sub_bad.index()], "outer.sub.bad must box");
    assert!(
        ta.forced_boxed[arr_esc.index()],
        "record with tainted field escaping into ArrayMake must conservatively box"
    );
    Ok(())
}

#[test]
fn malformed_and_dynamic_key_record_make_fails_closed() -> TestRes {
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let err_sym = intr.intern("err");
    let (_, r_fn, p) = b.begin_function(
        intr.intern("bad_rec_make"),
        &[
            ParamSpec::new(i64_f()),
            ParamSpec::new(atom_union_f(err_sym)),
        ],
        true,
        sp(),
    )?;
    let (_, c_err) = b.emit_const(r_fn, ConstVal::Atom(err_sym), atom_union_f(err_sym), sp())?;
    // Dynamic (non-const) key + odd arity
    let (_, dyn_r) = b.emit_prim(r_fn, PrimOp::RecordMake, &[p[0], c_err], rec_f(), sp())?;
    let (_, odd_r) = b.emit_prim(r_fn, PrimOp::RecordMake, &[p[0]], rec_f(), sp())?;
    // RecordWith on atom-tainted base fails closed
    let k_x = intr.intern("x");
    let (_, bad_w) = b.emit_prim(r_fn, PrimOp::RecordWith(k_x), &[c_err, p[0]], rec_f(), sp())?;
    // Theta loop carrying record with tainted field
    let (r_th, th_p) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
            ParamSpec::new(rec_f()),
        ],
    )?;
    let (_, c_false) = b.emit_const(
        r_th,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    b.set_region_results(r_th, &[c_false, th_p[0], th_p[1]])?;
    let (_, c_kx) = b.emit_const(r_fn, ConstVal::Atom(k_x), i64_f(), sp())?;
    let (_, r_clean_k) = b.emit_prim(r_fn, PrimOp::RecordMake, &[c_kx, c_err], rec_f(), sp())?;
    let (_, c_true) = b.emit_const(
        r_fn,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    let (_, th_out) = b.emit_theta(
        r_fn,
        r_th,
        &[c_true, r_clean_k],
        &[EdgeFact::typed(ZirType::Bool), rec_f()],
        sp(),
    )?;
    let (_, th_x) = b.emit_prim(
        r_fn,
        PrimOp::RecordGet(k_x),
        &[th_out[1]],
        atom_union_f(err_sym),
        sp(),
    )?;
    // Verify NodeKind import used cleanly
    assert!(matches!(
        NodeKind::Prim(PrimOp::RecordMake),
        NodeKind::Prim(_)
    ));
    b.set_region_results(r_fn, &[p[0]])?;
    let m = b.finish();
    let ta = analyze_taint_and_calls(&m, &ModuleRcPlan::default(), &region_preorder(&m));

    assert!(
        ta.forced_boxed[dyn_r.index()],
        "dynamic-key RecordMake must box"
    );
    assert!(
        ta.forced_boxed[odd_r.index()],
        "odd-arity RecordMake must box"
    );
    assert!(
        ta.forced_boxed[bad_w.index()],
        "RecordWith on tainted base must box"
    );
    assert!(
        ta.forced_boxed[th_x.index()],
        "Theta-carried tainted field must box"
    );
    Ok(())
}

#[test]
fn record_field_taint_region_and_consumer_propagation_cov() -> TestRes {
    use zed_zir::{ApplyTarget, ElseArm, ParBoolOp};
    let mut intr = Interner::new();
    let mut b = ModuleBuilder::new();
    let (err_sym, k_a, k_b, k_w) = (
        intr.intern("err"),
        intr.intern("a"),
        intr.intern("b"),
        intr.intern("w"),
    );
    let bool_f = EdgeFact::typed(ZirType::Bool);
    // Helper function using LoadParam + returning record (covers merge_slice + Func call exit)
    let (f_id, r_id, _) = b.begin_function(
        intr.intern("id_rec"),
        &[ParamSpec::new(rec_f())],
        false,
        sp(),
    )?;
    let (_, lp) = b.emit_load_param(r_id, 0, rec_f(), sp())?;
    b.set_region_results(r_id, &[lp])?;

    let (_, r_fn, p) = b.begin_function(
        intr.intern("cov_all"),
        &[ParamSpec::new(i64_f()), ParamSpec::new(bool_f.clone())],
        true,
        sp(),
    )?;
    let (_, c_err) = b.emit_const(r_fn, ConstVal::Atom(err_sym), atom_union_f(err_sym), sp())?;
    let (_, k_aw) = b.emit_prim(r_fn, PrimOp::AtomWrap(k_a), &[], i64_f(), sp())?;
    let (_, k_dyn) = b.emit_prim(r_fn, PrimOp::Add, &[p[0], p[0]], i64_f(), sp())?;
    let (_, r1) = b.emit_prim(r_fn, PrimOp::RecordMake, &[k_aw, c_err], rec_f(), sp())?;
    let (_, r_nest_w) = b.emit_prim(r_fn, PrimOp::RecordWith(k_w), &[p[0], r1], rec_f(), sp())?;
    let (_, r_nest_d) = b.emit_prim(r_fn, PrimOp::RecordMake, &[k_dyn, r1], rec_f(), sp())?;
    let (_, _) = b.emit_prim(r_fn, PrimOp::Eq, &[r1, r1], bool_f.clone(), sp())?;
    let (_, call_o) = b.emit_apply(r_fn, ApplyTarget::Direct(f_id), &[r1], &[rec_f()], sp())?;
    let (_, _) = b.emit_apply(r_fn, ApplyTarget::Indirect, &[p[0], r1], &[rec_f()], sp())?;

    // Gamma carrying tainted record
    let (r_g0, gp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(rec_f())])?;
    b.set_region_results(r_g0, &[gp0[0]])?;
    let (r_g1, gp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(rec_f())])?;
    b.set_region_results(r_g1, &[gp1[0]])?;
    let (_, g_o) = b.emit_gamma(r_fn, p[1], &[r1], &[r_g0, r_g1], &[rec_f()], sp())?;

    // ElseHandle with default_arm + slot > 0 result, and without default_arm
    let (r_eb, ebp) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(rec_f())])?;
    b.set_region_results(r_eb, &[ebp[0], ebp[0]])?;
    let (r_eh, ehp) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(atom_union_f(err_sym)),
            ParamSpec::new(rec_f()),
        ],
    )?;
    b.set_region_results(r_eh, &[ehp[1], ehp[1]])?;
    let (r_ed, edp) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(rec_f()), ParamSpec::new(rec_f())],
    )?;
    b.set_region_results(r_ed, &[edp[0], edp[1]])?;
    let arms = [ElseArm {
        atom: err_sym,
        handler: r_eh,
    }];
    let (_, e1_o) = b.emit_else_handle(
        r_fn,
        r_eb,
        &arms,
        Some(r_ed),
        &[r1],
        &[rec_f(), rec_f()],
        sp(),
    )?;
    let (r_eb2, eb2p) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(rec_f())])?;
    b.set_region_results(r_eb2, &[eb2p[0]])?;
    let (_, e2_o) = b.emit_else_handle(r_fn, r_eb2, &[], None, &[r1], &[rec_f()], sp())?;

    // ParBool + Lambda capturing tainted record
    let (r_pb, pbp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(rec_f())])?;
    let (_, pb_a) = b.emit_prim(r_pb, PrimOp::RecordGet(k_a), &[pbp[0]], i64_f(), sp())?;
    b.set_region_results(r_pb, &[pb_a])?;
    let (_, _) = b.emit_par_bool(r_fn, ParBoolOp::And, false, &[r1], &[r_pb], bool_f, sp())?;
    let (r_lam, lp_v) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(i64_f()), ParamSpec::new(rec_f())],
    )?;
    let (_, lam_a) = b.emit_prim(r_lam, PrimOp::RecordGet(k_a), &[lp_v[1]], i64_f(), sp())?;
    b.set_region_results(r_lam, &[lam_a])?;
    let (_, _) = b.emit_lambda(r_fn, r_lam, 1, 1, &[r1], rec_f(), sp())?;

    let (_, ga_call) = b.emit_prim(r_fn, PrimOp::RecordGet(k_a), &[call_o[0]], i64_f(), sp())?;
    let (_, ga_g) = b.emit_prim(r_fn, PrimOp::RecordGet(k_a), &[g_o[0]], i64_f(), sp())?;
    let (_, ga_e1) = b.emit_prim(r_fn, PrimOp::RecordGet(k_a), &[e1_o[1]], i64_f(), sp())?;
    let (_, ga_e2) = b.emit_prim(r_fn, PrimOp::RecordGet(k_a), &[e2_o[0]], i64_f(), sp())?;
    let (_, gw_in) = b.emit_prim(r_fn, PrimOp::RecordGet(k_w), &[r_nest_w], rec_f(), sp())?;
    let (_, gw_a) = b.emit_prim(r_fn, PrimOp::RecordGet(k_b), &[gw_in], i64_f(), sp())?;
    let (_, gd_a) = b.emit_prim(r_fn, PrimOp::RecordGet(k_b), &[r_nest_d], i64_f(), sp())?;
    b.set_region_results(r_fn, &[ga_call])?;

    let m = b.finish();
    let ta = analyze_taint_and_calls(&m, &ModuleRcPlan::default(), &region_preorder(&m));
    for v in [ga_call, ga_g, ga_e1, ga_e2, pb_a, lam_a, gw_a, gd_a] {
        assert!(ta.forced_boxed[v.index()], "propagated field must box");
    }
    Ok(())
}
