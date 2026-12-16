//! Structural aggregate, control-flow, deep nesting, and purity/rejection
//! integration tests for `zed-zir::ad_jvp`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, JvpConfig, JvpError, JvpKinkPolicy, ModuleBuilder,
    ParamSpec, PortOp, PrimOp, Purity, RegionKind, ZirModule, ZirType, jvp_function, jvp_module,
    plan_module_rc, validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn verify_jvp_module_sound(module: &ZirModule) -> TestRes {
    validate_module(module)?;
    let rc_plan = plan_module_rc(module)?;
    verify_rc_balance(module, &rc_plan)?;
    Ok(())
}

fn s(interner: &mut Interner, text: &str) -> SymId {
    interner.intern(text)
}

#[test]
fn aggregates_tuples_records_arrays_and_discrete_passthrough() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = s(&mut interner, "notDifferentiable");
    let fx = s(&mut interner, "x");
    let fy = s(&mut interner, "y");
    let tag_ok = s(&mut interner, "ok");

    let mut mb = ModuleBuilder::new();
    let fname = s(&mut interner, "agg_ops");
    let arr_ty = ZirType::Array(Box::new(ZirType::F64));
    let tup_ty = ZirType::Tuple(vec![ZirType::F64, ZirType::Int]);
    let rec_ty = ZirType::Record(vec![(fx, ZirType::F64), (fy, ZirType::F64)]);
    let (fid, body, params) = mb.begin_function(
        fname,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, arr_ty.clone()),
        ],
        true,
        sp,
    )?;
    let (x, n, arr_in) = (params[0], params[1], params[2]);

    // Discrete pass-through: int arith, comparisons, bool, bitwise, atom ops, ArrayLen
    let (_, i0) = mb.emit_const(
        body,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, i1) = mb.emit_const(
        body,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, n1) = mb.emit_prim(
        body,
        PrimOp::Add,
        &[n, i1],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, _mod) = mb.emit_prim(
        body,
        PrimOp::Mod,
        &[n1, i1],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, cmp) = mb.emit_prim(
        body,
        PrimOp::Lt,
        &[i0, n1],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, _not) = mb.emit_prim(
        body,
        PrimOp::Not,
        &[cmp],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, _band) = mb.emit_prim(
        body,
        PrimOp::BitAnd,
        &[n, i1],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, wrap) = mb.emit_prim(
        body,
        PrimOp::AtomWrap(tag_ok),
        &[n],
        EdgeFact::typed(ZirType::Atom(Some(tag_ok))),
        sp,
    )?;
    let (_, _is_ok) = mb.emit_prim(
        body,
        PrimOp::AtomIs(tag_ok),
        &[wrap],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, _len) = mb.emit_prim(
        body,
        PrimOp::ArrayLen,
        &[arr_in],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;

    // Tuples (including TupleMake/TupleGet with mixed continuous + discrete)
    let (_, tup) = mb.emit_prim(
        body,
        PrimOp::TupleMake,
        &[x, n1],
        EdgeFact::typed(tup_ty),
        sp,
    )?;
    let (_, t0) = mb.emit_prim(
        body,
        PrimOp::TupleGet(0),
        &[tup],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, _t1) = mb.emit_prim(
        body,
        PrimOp::TupleGet(1),
        &[tup],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;

    // Records (RecordMake, RecordGet, RecordWith)
    let (_, kx) = mb.emit_const(
        body,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp,
    )?;
    let (_, ky) = mb.emit_const(
        body,
        ConstVal::Atom(fy),
        EdgeFact::typed(ZirType::Atom(Some(fy))),
        sp,
    )?;
    let (_, rec) = mb.emit_prim(
        body,
        PrimOp::RecordMake,
        &[kx, t0, ky, x],
        EdgeFact::typed(rec_ty.clone()),
        sp,
    )?;
    let (_, rec2) = mb.emit_prim(
        body,
        PrimOp::RecordWith(fx),
        &[rec, x],
        EdgeFact::typed(rec_ty),
        sp,
    )?;
    let (_, rx) = mb.emit_prim(
        body,
        PrimOp::RecordGet(fx),
        &[rec2],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;

    // Arrays (ArrayMake, ArrayPush, ArraySet, ArrayConcat, ArraySlice, ArrayGet, ArrayPop)
    let (_, a_lit) = mb.emit_prim(
        body,
        PrimOp::ArrayMake,
        &[rx, x],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, a_push) = mb.emit_prim(
        body,
        PrimOp::ArrayPush,
        &[a_lit, x],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, a_set) = mb.emit_prim(
        body,
        PrimOp::ArraySet,
        &[a_push, i0, rx],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, a_cat) = mb.emit_prim(
        body,
        PrimOp::ArrayConcat,
        &[a_set, arr_in],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let (_, a_sl) = mb.emit_prim(
        body,
        PrimOp::ArraySlice,
        &[a_cat, i0, i1],
        EdgeFact::typed(arr_ty.clone()),
        sp,
    )?;
    let pop_ty = ZirType::Tuple(vec![arr_ty, ZirType::F64]);
    let (_, a_pop) = mb.emit_prim(body, PrimOp::ArrayPop, &[a_sl], EdgeFact::typed(pop_ty), sp)?;
    let (_, a_rem) = mb.emit_prim(
        body,
        PrimOp::TupleGet(0),
        &[a_pop],
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64))),
        sp,
    )?;
    let (_, a_el) = mb.emit_prim(
        body,
        PrimOp::ArrayGet,
        &[a_rem, i0],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;

    mb.set_region_results(body, &[a_el])?;
    mb.set_entry(fid);
    let res = jvp_module(&mb.finish(), &JvpConfig::strict_ieee(nd))?;
    verify_jvp_module_sound(&res.module)?;
    Ok(())
}

#[test]
fn structured_control_flow_gamma_theta_lambda_else_multi_result_and_deep_nesting() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = s(&mut interner, "notDifferentiable");
    let err_atom = s(&mut interner, "divByZero");

    let mut mb = ModuleBuilder::new();
    // Multi-result helper function (2 inputs -> 2 outputs)
    let pair_fn_sym = s(&mut interner, "pair_fn");
    let (f_pair, b_pair, p_pair) = mb.begin_function(
        pair_fn_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
        false,
        sp,
    )?;
    let (_, sum) = mb.emit_prim(
        b_pair,
        PrimOp::Add,
        &[p_pair[0], p_pair[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, prod) = mb.emit_prim(
        b_pair,
        PrimOp::Mul,
        &[p_pair[0], p_pair[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(b_pair, &[sum, prod])?;

    // Main exercising Lambda + Indirect Apply, Gamma, Theta, ElseHandle (named + default arm), LoadParam, Return
    let main_sym = s(&mut interner, "ctrl_main");
    let (f_main, b_main, pm) = mb.begin_function(
        main_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Int),
        ],
        true,
        sp,
    )?;
    let (_, x) = mb.emit_load_param(b_main, 0, EdgeFact::typed(ZirType::F64), sp)?;
    let (_, n) = mb.emit_load_param(b_main, 1, EdgeFact::typed(ZirType::Int), sp)?;

    // Direct call to multi-result helper
    let (_, pair_outs) = mb.emit_apply(
        b_main,
        ApplyTarget::Direct(f_pair),
        &[x, x],
        &[EdgeFact::typed(ZirType::F64), EdgeFact::typed(ZirType::F64)],
        sp,
    )?;

    // Lambda capturing `x` and taking 1 param `y`: (y) -> y * x
    let (lam_body, lam_p) = mb.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    let (_, ly) = mb.emit_load_param(lam_body, 0, EdgeFact::typed(ZirType::F64), sp)?;
    let (_, lcap) = mb.emit_load_param(lam_body, 1, EdgeFact::typed(ZirType::F64), sp)?;
    let (_, lprod) = mb.emit_prim(
        lam_body,
        PrimOp::Mul,
        &[ly, lcap],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(lam_body, &[lprod])?;
    let _ = lam_p;
    let fn_ty = ZirType::Function {
        params: vec![ZirType::F64],
        results: vec![ZirType::F64],
    };
    let (_, lam_val) = mb.emit_lambda(b_main, lam_body, 1, 1, &[x], EdgeFact::typed(fn_ty), sp)?;
    let (_, lam_res) = mb.emit_apply(
        b_main,
        ApplyTarget::Indirect,
        &[lam_val, pair_outs[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;

    // Theta loop carrying (acc: F64, i: Int)
    let (th_body, th_p) = mb.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    let (_, th_one) = mb.emit_const(
        th_body,
        ConstVal::Int(Int::one()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, th_zero) = mb.emit_const(
        th_body,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, next_acc) = mb.emit_prim(
        th_body,
        PrimOp::Add,
        &[th_p[0], th_p[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, next_i) = mb.emit_prim(
        th_body,
        PrimOp::Sub,
        &[th_p[1], th_one],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, cont) = mb.emit_prim(
        th_body,
        PrimOp::Gt,
        &[next_i, th_zero],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb.set_region_results(th_body, &[cont, next_acc, next_i])?;
    let (_, th_outs) = mb.emit_theta(
        b_main,
        th_body,
        &[lam_res[0], n],
        &[EdgeFact::typed(ZirType::F64), EdgeFact::typed(ZirType::Int)],
        sp,
    )?;

    // ElseHandle with both named arm and default arm + LoadParam inside handler
    let (eb, ep) = mb.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    mb.set_region_results(eb, &[ep[0]])?;
    let (eh, _) = mb.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Atom(Some(err_atom))),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    let (_, _caught) =
        mb.emit_load_param(eh, 0, EdgeFact::typed(ZirType::Atom(Some(err_atom))), sp)?;
    let (_, eh_x) = mb.emit_load_param(eh, 1, EdgeFact::typed(ZirType::F64), sp)?;
    mb.set_region_results(eh, &[eh_x])?;
    let (ed, edp) = mb.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Atom(None)),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    mb.set_region_results(ed, &[edp[1]])?;
    let (_, e_outs) = mb.emit_else_handle(
        b_main,
        eb,
        &[ElseArm {
            atom: err_atom,
            handler: eh,
        }],
        Some(ed),
        &[th_outs[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;

    let (_, final_v) = mb.emit_prim(
        b_main,
        PrimOp::Add,
        &[e_outs[0], pair_outs[1]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let _ = pm;
    mb.set_region_results(b_main, &[final_v])?;
    mb.emit_return(b_main, &[final_v], sp)?;
    mb.set_entry(f_main);
    let res = jvp_module(&mb.finish(), &JvpConfig::strict_ieee(nd))?;
    verify_jvp_module_sound(&res.module)?;

    // Deep 300-level nested Gamma chain proving O(1) Rust call stack (no native recursion).
    let mut mb_deep = ModuleBuilder::new();
    let deep_sym = s(&mut interner, "deep_gamma");
    let (fd, bd, pd) = mb_deep.begin_function(
        deep_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Bool),
        ],
        true,
        sp,
    )?;
    let mut cur_reg = bd;
    let mut cur_x = pd[0];
    let mut cur_c = pd[1];
    let mut chain = Vec::with_capacity(300);
    for _ in 0..300 {
        let specs = [
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Bool),
        ];
        let (b0, p0) = mb_deep.create_region(RegionKind::GammaBranch, &specs)?;
        let (b1, p1) = mb_deep.create_region(RegionKind::GammaBranch, &specs)?;
        mb_deep.set_region_results(b0, &[p0[0]])?;
        let (_, g_out) = mb_deep.emit_gamma(
            cur_reg,
            cur_c,
            &[cur_x, cur_c],
            &[b0, b1],
            &[EdgeFact::typed(ZirType::F64)],
            sp,
        )?;
        chain.push((cur_reg, g_out[0]));
        cur_reg = b1;
        cur_x = p1[0];
        cur_c = p1[1];
    }
    mb_deep.set_region_results(cur_reg, &[cur_x])?;
    for (rid, out_v) in chain {
        mb_deep.set_region_results(rid, &[out_v])?;
    }
    mb_deep.set_entry(fd);
    let deep_res = jvp_module(&mb_deep.finish(), &JvpConfig::strict_ieee(nd))?;
    verify_jvp_module_sound(&deep_res.module)?;
    assert_eq!(deep_res.stats.regions_transformed, 601);
    Ok(())
}

#[test]
fn purity_state_and_unsupported_primop_rejections() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = s(&mut interner, "notDifferentiable");
    let port = s(&mut interner, "sensor");
    let cfg = JvpConfig::strict_ieee(nd);

    // 1. State token rejection (pure passthrough of State(port) with no PortCall)
    let mut mb_state = ModuleBuilder::new();
    let f1 = s(&mut interner, "with_state");
    let (fid, b, p) = mb_state.begin_function(
        f1,
        &[ParamSpec::typed(None, ZirType::State(port))],
        true,
        sp,
    )?;
    mb_state.set_region_results(b, &[p[0]])?;
    mb_state.set_entry(fid);
    assert!(matches!(
        jvp_module(&mb_state.finish(), &cfg),
        Err(JvpError::StateTokenNotDifferentiable { port: got, .. }) if got == port
    ));

    // 2. Impure node rejection
    let mut mb_imp = ModuleBuilder::new();
    let f2 = s(&mut interner, "impure_node");
    let (fid2, b2, p2) =
        mb_imp.begin_function(f2, &[ParamSpec::typed(None, ZirType::F64)], true, sp)?;
    let (_, v2) = mb_imp.emit_prim(
        b2,
        PrimOp::Neg,
        &[p2[0]],
        EdgeFact::typed(ZirType::F64).with_purity(Purity::Impure),
        sp,
    )?;
    mb_imp.set_region_results(b2, &[v2])?;
    mb_imp.set_entry(fid2);
    assert!(matches!(
        jvp_module(&mb_imp.finish(), &cfg),
        Err(JvpError::ImpureNode {
            purity: Purity::Impure,
            ..
        })
    ));

    // 3. Unsupported PrimOp (SetMake) rejection
    let mut mb_set = ModuleBuilder::new();
    let f3 = s(&mut interner, "set_op");
    let (fid3, b3, p3) =
        mb_set.begin_function(f3, &[ParamSpec::typed(None, ZirType::Int)], true, sp)?;
    let (_, s_v) = mb_set.emit_prim(
        b3,
        PrimOp::SetMake,
        &[p3[0]],
        EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int))),
        sp,
    )?;
    mb_set.set_region_results(b3, &[s_v])?;
    mb_set.set_entry(fid3);
    assert!(matches!(
        jvp_module(&mb_set.finish(), &cfg),
        Err(JvpError::UnsupportedPrimOp {
            op: PrimOp::SetMake,
            ..
        })
    ));

    // 4. Valid PortCall rejection -> ImpurePortCall
    let mut mb_pc = ModuleBuilder::new();
    let f4 = s(&mut interner, "port_call_fn");
    let (fid4, b4, p4) = mb_pc.begin_function(
        f4,
        &[ParamSpec::typed(None, ZirType::State(port))],
        true,
        sp,
    )?;
    let (_, po4) = mb_pc.emit_port_call(
        b4,
        port,
        PortOp::Read,
        &[p4[0]],
        &[
            EdgeFact::typed(ZirType::F64),
            EdgeFact::typed(ZirType::State(port)),
        ],
        sp,
    )?;
    mb_pc.set_region_results(b4, &[po4[0], po4[1]])?;
    mb_pc.set_entry(fid4);
    assert!(matches!(
        jvp_module(&mb_pc.finish(), &cfg),
        Err(JvpError::ImpurePortCall { port: got, .. }) if got == port
    ));
    Ok(())
}

#[test]
fn zero_tangent_aggregates_record_edges_kink_propagation_and_rooted_ctrl() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let nd = s(&mut interner, "notDifferentiable");
    let fx = s(&mut interner, "x");
    let fy = s(&mut interner, "y");
    let fz = s(&mut interner, "z");
    let err_a = s(&mut interner, "bad");

    let mut mb = ModuleBuilder::new();
    // 0-result helper & 1-result discrete helper
    let f0_sym = s(&mut interner, "void_fn");
    let (f0, b0, _) =
        mb.begin_function(f0_sym, &[ParamSpec::typed(None, ZirType::F64)], false, sp)?;
    mb.set_region_results(b0, &[])?;
    let fint_sym = s(&mut interner, "int_fn");
    let (fint, bint, pint) =
        mb.begin_function(fint_sym, &[ParamSpec::typed(None, ZirType::Int)], false, sp)?;
    mb.set_region_results(bint, &[pint[0]])?;

    // Multi-result kinky helper returning (abs(x), int_pass)
    let fk_sym = s(&mut interner, "kinky_pair");
    let (fk, bk, pk) = mb.begin_function(
        fk_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Int),
        ],
        false,
        sp,
    )?;
    let (_, ka) = mb.emit_prim(bk, PrimOp::Abs, &[pk[0]], EdgeFact::typed(ZirType::F64), sp)?;
    mb.set_region_results(bk, &[ka, pk[1]])?;

    // Main exercising:
    // - Constant Tuple/Record/Array zero-tangent materialization (zero.rs!)
    // - TupleGet/RecordGet/ArrayGet on Zero and Unit tangents
    // - RecordWith inserting new field `z`, RecordMake with typed Atom param key, empty ArrayMake
    // - 0-result + multi-result kinky Direct apply + 0-result/2-result Lambda capturing Int + kinky Lambda
    // - Gamma with kinky branch, ElseHandle without default arm & kinky body, Theta with kinky body
    let main_sym = s(&mut interner, "full_ctrl_edge");
    let tup_c_ty = ZirType::Tuple(vec![ZirType::F64, ZirType::Int]);
    let rec_c_ty = ZirType::Record(vec![(fx, ZirType::F64), (fy, ZirType::Int)]);
    let arr_c_ty = ZirType::Array(Box::new(ZirType::F64));
    let tup_d_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Bool]);
    let rec_d_ty = ZirType::Record(vec![(fx, ZirType::Int)]);
    let arr_d_ty = ZirType::Array(Box::new(ZirType::Int));
    let (fm, bm, pm) = mb.begin_function(
        main_sym,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::Bool),
            ParamSpec::typed(None, ZirType::Atom(Some(fx))),
            ParamSpec::typed(None, tup_d_ty),
            ParamSpec::typed(None, rec_d_ty),
            ParamSpec::typed(None, arr_d_ty),
        ],
        true,
        sp,
    )?;
    let (x, n, cond, key_p, td, rd, ad) = (pm[0], pm[1], pm[2], pm[3], pm[4], pm[5], pm[6]);
    let (_, i0) = mb.emit_const(
        bm,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, c1) = mb.emit_const(
        bm,
        ConstVal::F64(CanonF64::new(1.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    // Constant Tuple, Record, empty Array -> Zero tangents materialized via Gamma!
    let (_, ctup) = mb.emit_const(bm, ConstVal::Unit, EdgeFact::typed(tup_c_ty.clone()), sp)?;
    let (_, crec) = mb.emit_const(bm, ConstVal::Unit, EdgeFact::typed(rec_c_ty.clone()), sp)?;
    let (_, carr) = mb.emit_const(bm, ConstVal::Unit, EdgeFact::typed(arr_c_ty.clone()), sp)?;
    let (_, _tg0) = mb.emit_prim(
        bm,
        PrimOp::TupleGet(0),
        &[ctup],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, _tgu) = mb.emit_prim(
        bm,
        PrimOp::TupleGet(0),
        &[td],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, _rg0) = mb.emit_prim(
        bm,
        PrimOp::RecordGet(fx),
        &[crec],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, _rgu) = mb.emit_prim(
        bm,
        PrimOp::RecordGet(fx),
        &[rd],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, _ag0) = mb.emit_prim(
        bm,
        PrimOp::ArrayGet,
        &[carr, i0],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, _agu) = mb.emit_prim(
        bm,
        PrimOp::ArrayGet,
        &[ad, i0],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    // RecordMake with typed Atom param key + RecordWith inserting brand-new field `z` + empty ArrayMake
    let (_, r_pk) = mb.emit_prim(
        bm,
        PrimOp::RecordMake,
        &[key_p, x],
        EdgeFact::typed(ZirType::Record(vec![(fx, ZirType::F64)])),
        sp,
    )?;
    let (_, _r_new) = mb.emit_prim(
        bm,
        PrimOp::RecordWith(fz),
        &[r_pk, x],
        EdgeFact::typed(ZirType::Record(vec![
            (fx, ZirType::F64),
            (fz, ZirType::F64),
        ])),
        sp,
    )?;
    let (_, _a_empty) = mb.emit_prim(
        bm,
        PrimOp::ArrayMake,
        &[],
        EdgeFact::typed(arr_c_ty.clone()),
        sp,
    )?;
    // 0-result call + 1-result discrete call + multi-result kinky call
    let (_, _) = mb.emit_apply(bm, ApplyTarget::Direct(f0), &[x], &[], sp)?;
    let (_, _) = mb.emit_apply(
        bm,
        ApplyTarget::Direct(fint),
        &[n],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    let (_, kp_outs) = mb.emit_apply(
        bm,
        ApplyTarget::Direct(fk),
        &[x, n],
        &[EdgeFact::typed(ZirType::F64), EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    // 0-result Lambda & 2-result kinky Lambda capturing discrete `n: Int`
    let (l0b, _) = mb.create_region(RegionKind::Lambda, &[ParamSpec::typed(None, ZirType::Int)])?;
    mb.set_region_results(l0b, &[])?;
    let (_, _l0v) = mb.emit_lambda(
        bm,
        l0b,
        0,
        0,
        &[n],
        EdgeFact::typed(ZirType::Function {
            params: vec![],
            results: vec![],
        }),
        sp,
    )?;
    let (l2b, l2p) = mb.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Int),
        ],
    )?;
    let (_, l2a) = mb.emit_prim(
        l2b,
        PrimOp::Abs,
        &[l2p[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(l2b, &[l2a, l2p[1]])?;
    let (_, l2v) = mb.emit_lambda(
        bm,
        l2b,
        1,
        2,
        &[n],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::F64],
            results: vec![ZirType::F64, ZirType::Int],
        }),
        sp,
    )?;
    let (_, l2_outs) = mb.emit_apply(
        bm,
        ApplyTarget::Indirect,
        &[l2v, x],
        &[EdgeFact::typed(ZirType::F64), EdgeFact::typed(ZirType::Int)],
        sp,
    )?;
    // Gamma forwarding constant Tuple/Record/Array (forces zero.rs materialization!) + kinky branch
    let g_specs = [
        ParamSpec::typed(None, tup_c_ty.clone()),
        ParamSpec::typed(None, rec_c_ty.clone()),
        ParamSpec::typed(None, arr_c_ty.clone()),
        ParamSpec::typed(None, ZirType::F64),
    ];
    let (gb0, gp0) = mb.create_region(RegionKind::GammaBranch, &g_specs)?;
    mb.set_region_results(gb0, &[gp0[3]])?;
    let (gb1, gp1) = mb.create_region(RegionKind::GammaBranch, &g_specs)?;
    let (_, g_abs) = mb.emit_prim(
        gb1,
        PrimOp::Abs,
        &[gp1[3]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(gb1, &[g_abs])?;
    let (_, g_outs) = mb.emit_gamma(
        bm,
        cond,
        &[ctup, crec, carr, l2_outs[0]],
        &[gb0, gb1],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    // Theta with kinky body calling fk + ElseHandle with NO default arm & kinky body
    let (tb, tp) = mb.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::typed(None, ZirType::F64),
            ParamSpec::typed(None, ZirType::Bool),
        ],
    )?;
    let (_, ta) = mb.emit_prim(tb, PrimOp::Abs, &[tp[0]], EdgeFact::typed(ZirType::F64), sp)?;
    mb.set_region_results(tb, &[tp[1], ta, tp[1]])?;
    let (_, t_outs) = mb.emit_theta(
        bm,
        tb,
        &[g_outs[0], cond],
        &[
            EdgeFact::typed(ZirType::F64),
            EdgeFact::typed(ZirType::Bool),
        ],
        sp,
    )?;
    let (eb, ep) = mb.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::typed(None, ZirType::F64)],
    )?;
    let (_, ea) = mb.emit_prim(eb, PrimOp::Abs, &[ep[0]], EdgeFact::typed(ZirType::F64), sp)?;
    mb.set_region_results(eb, &[ea])?;
    let (eh, ehp) = mb.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::typed(None, ZirType::Atom(Some(err_a))),
            ParamSpec::typed(None, ZirType::F64),
        ],
    )?;
    mb.set_region_results(eh, &[ehp[1]])?;
    let (_, e_outs) = mb.emit_else_handle(
        bm,
        eb,
        &[ElseArm {
            atom: err_a,
            handler: eh,
        }],
        None,
        &[t_outs[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, out_v) = mb.emit_prim(
        bm,
        PrimOp::Add,
        &[e_outs[0], kp_outs[0]],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let _ = c1;
    mb.set_region_results(bm, &[out_v])?;
    mb.set_entry(fm);
    let mod_full = mb.finish();
    // Rooted jvp_function walks Gamma, Theta, Lambda, ElseHandle in analyze.rs!
    let r_root = jvp_function(&mod_full, fm, &JvpConfig::strict_ieee(nd))?;
    verify_jvp_module_sound(&r_root.module)?;
    // Also run under ZeroSubgradient to hit attach_not_diff_atom(None) paths.
    let mut cfg_z = JvpConfig::reals(nd);
    cfg_z.kink_policy = JvpKinkPolicy::ZeroSubgradient;
    let r_z = jvp_function(&mod_full, fm, &cfg_z)?;
    verify_jvp_module_sound(&r_z.module)?;

    // RecordMake malformed key (non-atom Int) & odd input count -> MalformedOperand
    let mut mb_rk = ModuleBuilder::new();
    let frk_s = s(&mut interner, "bad_rec");
    let (frk, brk, prk) = mb_rk.begin_function(
        frk_s,
        &[
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::typed(None, ZirType::F64),
        ],
        true,
        sp,
    )?;
    let (_, rv) = mb_rk.emit_prim(
        brk,
        PrimOp::RecordMake,
        &[prk[0], prk[1]],
        EdgeFact::typed(ZirType::Record(vec![(fx, ZirType::F64)])),
        sp,
    )?;
    mb_rk.set_region_results(brk, &[rv])?;
    mb_rk.set_entry(frk);
    assert!(matches!(
        jvp_module(&mb_rk.finish(), &JvpConfig::strict_ieee(nd)),
        Err(
            JvpError::InvalidZir(zed_zir::ZirError::ArityMismatch { .. })
                | JvpError::MalformedOperand { .. }
        )
    ));

    let mut mb_ro = ModuleBuilder::new();
    let fro_s = s(&mut interner, "odd_rec");
    let (fro, bro, pro) = mb_ro.begin_function(
        fro_s,
        &[ParamSpec::typed(None, ZirType::Atom(Some(fx)))],
        true,
        sp,
    )?;
    let (_, rov) = mb_ro.emit_prim(
        bro,
        PrimOp::RecordMake,
        &[pro[0]],
        EdgeFact::typed(ZirType::Record(vec![])),
        sp,
    )?;
    mb_ro.set_region_results(bro, &[rov])?;
    mb_ro.set_entry(fro);
    assert!(matches!(
        jvp_module(&mb_ro.finish(), &JvpConfig::strict_ieee(nd)),
        Err(
            JvpError::InvalidZir(zed_zir::ZirError::ArityMismatch { .. })
                | JvpError::MalformedOperand { .. }
        )
    ));
    Ok(())
}
