#![forbid(unsafe_code)]
//! Polymorphic linearity (`Gamma`, `Theta`, `ElseHandle`, `Lambda`, `Return`,
//! same-SCC `Apply`, `Lambda` `ZirType::Function` output mismatch) and
//! `TrmcHoleOp` codec coverage regressions for `R7-CONV-ZIR` + `R3-R3-T1b`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, ParamSpec, PortOp, PrimOp,
    RegionId, RegionKind, ReuseLayout, ReuseLoopPlan, ReuseLoopStats, TrmcHoleOp, TrmcLoweredFunc,
    ValueId, ZirError, ZirType, decode_reuse_loop_plan, encode_reuse_loop_plan, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn assert_port_reason(b: ModuleBuilder, needle: &str) {
    let res = validate_module(&b.finish());
    assert!(
        matches!(res, Err(ZirError::PortStateViolation { reason, .. }) if reason.contains(needle)),
        "expected PortStateViolation containing {needle:?}, got {res:?}"
    );
}

fn mk_poly_caller(
    interner: &mut Interner,
    name: &str,
    use_state: bool,
    p_io: zed_intern::SymId,
) -> Result<(ModuleBuilder, RegionId, ValueId, ValueId), ZirError> {
    let arg_f = if use_state {
        EdgeFact::typed(ZirType::State(p_io))
    } else {
        EdgeFact::typed(ZirType::Int)
    };
    let mut b = ModuleBuilder::new();
    let (fid, r, ps) = b.begin_function(
        interner.intern(name),
        &[
            ParamSpec::new(arg_f),
            ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    Ok((b, r, ps[0], ps[1]))
}

#[test]
fn r7_polymorphic_gamma_theta_else_lambda_return_sound_for_int_and_rejected_for_state() -> TestRes {
    let mut interner = Interner::new();
    let p_io = interner.intern("io");
    let err_a = interner.intern("err_a");
    let unk = EdgeFact::unknown();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let int_f = EdgeFact::typed(ZirType::Int);

    // 1. Polymorphic helper: `Return [x, id_unk(x)]` (use-after-consume) -> Ok for Int, MSG_RET_USED for State.
    for use_state in [false, true] {
        let (mut b, r, arg, _) = mk_poly_caller(&mut interner, "p_ret_used", use_state, p_io)?;
        let (id_f, id_r, id_p) = b.begin_function(
            interner.intern("id"),
            &[ParamSpec::new(unk.clone())],
            false,
            sp(),
        )?;
        b.set_region_results(id_r, &[id_p[0]])?;
        let (hf, hr, hp) = b.begin_function(
            interner.intern("h_ret_used"),
            &[ParamSpec::new(unk.clone())],
            false,
            sp(),
        )?;
        let (_, mid) = b.emit_apply(
            hr,
            ApplyTarget::Direct(id_f),
            &[hp[0]],
            std::slice::from_ref(&unk),
            sp(),
        )?;
        b.set_region_results(hr, &[hp[0], mid[0]])?;
        let (_, o) = b.emit_apply(
            r,
            ApplyTarget::Direct(hf),
            &[arg],
            &[unk.clone(), unk.clone()],
            sp(),
        )?;
        b.set_region_results(r, &[o[0], o[1]])?;
        if use_state {
            assert_port_reason(b, "already-consumed");
        } else {
            validate_module(&b.finish())?;
        }
    }

    // 2. Polymorphic helper: Gamma using `x` as branch predicate -> Ok for Int, MSG_BAD_IN for State.
    for use_state in [false, true] {
        let (mut b, r, arg, _) = mk_poly_caller(&mut interner, "p_g_pred", use_state, p_io)?;
        let (hf, hr, hp) = b.begin_function(
            interner.intern("h_g_pred"),
            &[ParamSpec::new(unk.clone())],
            false,
            sp(),
        )?;
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c0) = b.emit_const(b0, ConstVal::Int(Int::from(0)), int_f.clone(), sp())?;
        b.set_region_results(b0, &[c0])?;
        let (_, go) = b.emit_gamma(hr, hp[0], &[], &[b0], std::slice::from_ref(&int_f), sp())?;
        b.set_region_results(hr, &[go[0]])?;
        let (_, o) = b.emit_apply(
            r,
            ApplyTarget::Direct(hf),
            &[arg],
            std::slice::from_ref(&int_f),
            sp(),
        )?;
        b.set_region_results(r, &[o[0]])?;
        if use_state {
            assert_port_reason(b, "gamma predicate");
        } else {
            validate_module(&b.finish())?;
        }
    }

    // 3. Polymorphic helper: Gamma consuming `x` twice across two Gammas & aliased outer return ->
    // Ok for Int, MSG_FORK / MSG_ALIAS_CHILD for State.
    for use_state in [false, true] {
        let (mut b, r, arg, cond) = mk_poly_caller(&mut interner, "p_g_fork", use_state, p_io)?;
        let (hf, hr, hp) = b.begin_function(
            interner.intern("h_g_fork"),
            &[ParamSpec::new(bool_f.clone()), ParamSpec::new(unk.clone())],
            false,
            sp(),
        )?;
        let (b0, bp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
        b.set_region_results(b0, &[bp0[0]])?;
        let (_, g1) = b.emit_gamma(hr, hp[0], &[hp[1]], &[b0], std::slice::from_ref(&unk), sp())?;
        let (b1, bp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
        b.set_region_results(b1, &[bp1[0]])?;
        let (_, g2) = b.emit_gamma(hr, hp[0], &[hp[1]], &[b1], std::slice::from_ref(&unk), sp())?;
        b.set_region_results(hr, &[g1[0], g2[0]])?;
        let (_, o) = b.emit_apply(
            r,
            ApplyTarget::Direct(hf),
            &[cond, arg],
            &[unk.clone(), unk.clone()],
            sp(),
        )?;
        b.set_region_results(r, &[o[0], o[1]])?;
        if use_state {
            assert_port_reason(b, "more than once");
        } else {
            validate_module(&b.finish())?;
        }
    }

    // 4. Polymorphic helper: Gamma branch consuming AND returning outer `x` -> Ok for Int, MSG_ALIAS_CHILD for State.
    for use_state in [false, true] {
        let (mut b, r, arg, cond) = mk_poly_caller(&mut interner, "p_g_outer", use_state, p_io)?;
        let (id_f, id_r, id_p) = b.begin_function(
            interner.intern("id_o"),
            &[ParamSpec::new(unk.clone())],
            false,
            sp(),
        )?;
        b.set_region_results(id_r, &[id_p[0]])?;
        let (hf, hr, hp) = b.begin_function(
            interner.intern("h_g_outer"),
            &[ParamSpec::new(bool_f.clone()), ParamSpec::new(unk.clone())],
            false,
            sp(),
        )?;
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let _ = b.emit_apply(
            b0,
            ApplyTarget::Direct(id_f),
            &[hp[1]],
            std::slice::from_ref(&unk),
            sp(),
        )?;
        let (b0_in, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(b0_in, &[hp[1]])?;
        let (_, gi) = b.emit_gamma(b0, hp[0], &[], &[b0_in], std::slice::from_ref(&unk), sp())?;
        b.set_region_results(b0, &[gi[0]])?;
        let (_, go) = b.emit_gamma(hr, hp[0], &[], &[b0], std::slice::from_ref(&unk), sp())?;
        b.set_region_results(hr, &[go[0]])?;
        let (_, o) = b.emit_apply(
            r,
            ApplyTarget::Direct(hf),
            &[cond, arg],
            std::slice::from_ref(&unk),
            sp(),
        )?;
        b.set_region_results(r, &[o[0]])?;
        if use_state {
            assert_port_reason(b, "more than once");
        } else {
            validate_module(&b.finish())?;
        }
    }

    // 5. Polymorphic helper: Theta using outer `x` & Theta using `x` as condition -> Ok for Int, rejected for State.
    for use_state in [false, true] {
        let (mut b, r, arg, _) = mk_poly_caller(&mut interner, "p_th_outer", use_state, p_io)?;
        let (hf, hr, hp) = b.begin_function(
            interner.intern("h_th_outer"),
            &[ParamSpec::new(unk.clone())],
            false,
            sp(),
        )?;
        let (tb, _) = b.create_region(RegionKind::ThetaBody, &[])?;
        b.set_region_results(tb, &[hp[0]])?;
        let _ = b.emit_theta(hr, tb, &[], &[], sp())?;
        let (_, c0) = b.emit_const(hr, ConstVal::Int(Int::from(0)), int_f.clone(), sp())?;
        b.set_region_results(hr, &[c0])?;
        let (_, o) = b.emit_apply(
            r,
            ApplyTarget::Direct(hf),
            &[arg],
            std::slice::from_ref(&int_f),
            sp(),
        )?;
        b.set_region_results(r, &[o[0]])?;
        if use_state {
            assert_port_reason(b, "loop body");
        } else {
            validate_module(&b.finish())?;
        }
    }

    for use_state in [false, true] {
        let (mut b, r, arg, _) = mk_poly_caller(&mut interner, "p_th_cond", use_state, p_io)?;
        let (bf, br, bp) = b.begin_function(
            interner.intern("bot_poly"),
            &[ParamSpec::new(bool_f.clone())],
            false,
            sp(),
        )?;
        let (_, bo) = b.emit_apply(
            br,
            ApplyTarget::Direct(bf),
            &[bp[0]],
            std::slice::from_ref(&unk),
            sp(),
        )?;
        b.set_region_results(br, &[bo[0]])?;
        let (hf, hr, hp) = b.begin_function(
            interner.intern("h_th_cond"),
            &[ParamSpec::new(unk.clone())],
            false,
            sp(),
        )?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(unk.clone())])?;
        let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp())?;
        let (_, next) = b.emit_apply(
            tb,
            ApplyTarget::Direct(bf),
            &[cf],
            std::slice::from_ref(&unk),
            sp(),
        )?;
        b.set_region_results(tb, &[tp[0], next[0]])?;
        let (_, to) = b.emit_theta(hr, tb, &[hp[0]], std::slice::from_ref(&unk), sp())?;
        b.set_region_results(hr, &[to[0]])?;
        let (_, o) = b.emit_apply(
            r,
            ApplyTarget::Direct(hf),
            &[arg],
            std::slice::from_ref(&unk),
            sp(),
        )?;
        b.set_region_results(r, &[o[0]])?;
        if use_state {
            assert_port_reason(b, "state output");
        } else {
            validate_module(&b.finish())?;
        }
    }

    // 6. Polymorphic helper: ElseHandle consuming `x` in body AND returning `x` in handler -> MSG_ELSE_BOTH.
    for use_state in [false, true] {
        let (mut b, r, arg, _) = mk_poly_caller(&mut interner, "p_eh_both", use_state, p_io)?;
        let (id_f, id_r, id_p) = b.begin_function(
            interner.intern("id_eh"),
            &[ParamSpec::new(unk.clone())],
            false,
            sp(),
        )?;
        b.set_region_results(id_r, &[id_p[0]])?;
        let (hf, hr, hp) = b.begin_function(
            interner.intern("h_eh_both"),
            &[ParamSpec::new(unk.clone())],
            false,
            sp(),
        )?;
        let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(unk.clone())])?;
        let (_, ec) = b.emit_apply(
            eb,
            ApplyTarget::Direct(id_f),
            &[ebp[0]],
            std::slice::from_ref(&unk),
            sp(),
        )?;
        b.set_region_results(eb, &[ec[0]])?;
        let (ea, eap) = b.create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(err_a)))),
                ParamSpec::new(unk.clone()),
            ],
        )?;
        b.set_region_results(ea, &[eap[1]])?;
        let (_, eo) = b.emit_else_handle(
            hr,
            eb,
            &[ElseArm {
                atom: err_a,
                handler: ea,
            }],
            None,
            &[hp[0]],
            std::slice::from_ref(&unk),
            sp(),
        )?;
        b.set_region_results(hr, &[eo[0]])?;
        let (_, o) = b.emit_apply(
            r,
            ApplyTarget::Direct(hf),
            &[arg],
            std::slice::from_ref(&unk),
            sp(),
        )?;
        b.set_region_results(r, &[o[0]])?;
        if use_state {
            assert_port_reason(b, "both else-handle");
        } else {
            validate_module(&b.finish())?;
        }
    }

    // 7. Polymorphic helper: Lambda capturing `x` OR directly referencing outer `x`.
    for (direct_outer, needle) in [(false, "capture"), (true, "captured outer")] {
        for use_state in [false, true] {
            let (mut b, r, arg, _) = mk_poly_caller(&mut interner, "p_lam", use_state, p_io)?;
            let (hf, hr, hp) = b.begin_function(
                interner.intern("h_lam"),
                &[ParamSpec::new(unk.clone())],
                false,
                sp(),
            )?;
            let lam = if direct_outer {
                let (lb, _) = b.create_region(RegionKind::Lambda, &[])?;
                b.set_region_results(lb, &[hp[0]])?;
                let (_, lv) = b.emit_lambda(hr, lb, 0, 1, &[], unk.clone(), sp())?;
                lv
            } else {
                let (lb, lps) =
                    b.create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])?;
                b.set_region_results(lb, &[lps[0]])?;
                let (_, lv) = b.emit_lambda(hr, lb, 0, 1, &[hp[0]], unk.clone(), sp())?;
                lv
            };
            b.set_region_results(hr, &[lam])?;
            let (_, o) = b.emit_apply(
                r,
                ApplyTarget::Direct(hf),
                &[arg],
                std::slice::from_ref(&unk),
                sp(),
            )?;
            b.set_region_results(r, &[o[0]])?;
            if use_state {
                assert_port_reason(b, needle);
            } else {
                validate_module(&b.finish())?;
            }
        }
    }

    Ok(())
}

#[test]
fn r7_summary_check_and_reuse_loop_codec_edge_coverage() -> TestRes {
    let mut interner = Interner::new();
    let p_io = interner.intern("io");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk = EdgeFact::unknown();
    let fn_st = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::State(p_io)],
        results: vec![ZirType::State(p_io)],
    });

    // 1. Uncalled Lambda typed Function([State] -> [State]) whose body returns Const(Int) -> MSG_BAD_OUT.
    let mut b = ModuleBuilder::new();
    let (fid, r, _) = b.begin_function(interner.intern("lam_sig_bad_out"), &[], true, sp())?;
    b.set_entry(fid);
    let (lb, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(st_io.clone())])?;
    let (_, c1) = b.emit_const(lb, ConstVal::Int(Int::from(1)), int_f.clone(), sp())?;
    b.set_region_results(lb, &[c1])?;
    let (_, lam) = b.emit_lambda(r, lb, 1, 1, &[], fn_st, sp())?;
    b.set_region_results(r, &[lam])?;
    assert_port_reason(b, "state output");

    // 2. Theta back-edge `rv: Int -> pv: State(io)` with `ov: Unknown` -> MSG_BAD_OUT.
    let mut b = ModuleBuilder::new();
    let (fid, r, ps) = b.begin_function(
        interner.intern("th_back_int_to_st"),
        &[ParamSpec::new(st_io.clone())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (tb, _) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(st_io.clone())])?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp())?;
    let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), int_f.clone(), sp())?;
    b.set_region_results(tb, &[cf, c1])?;
    let (_, to) = b.emit_theta(r, tb, &[ps[0]], std::slice::from_ref(&unk), sp())?;
    b.set_region_results(r, &[to[0]])?;
    assert_port_reason(b, "state output");

    // 3. Same-SCC self-recursive Apply returning State(io) into concrete Int output -> MSG_BAD_OUT.
    let mut b = ModuleBuilder::new();
    let (fid, r, ps) = b.begin_function(
        interner.intern("rec_bad_out"),
        &[ParamSpec::new(st_io.clone())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, o) = b.emit_apply(
        r,
        ApplyTarget::Direct(fid),
        &[ps[0]],
        std::slice::from_ref(&int_f),
        sp(),
    )?;
    let (_, c0) = b.emit_const(r, ConstVal::Int(Int::from(0)), int_f.clone(), sp())?;
    let (_, pushed) = b.emit_port_call(
        r,
        p_io,
        PortOp::Push,
        &[ps[0], c0],
        std::slice::from_ref(&st_io),
        sp(),
    )?;
    let _ = o;
    b.set_region_results(r, &[pushed[0]])?;
    assert_port_reason(b, "state output");

    // 4. Transitive inherited poly violation via wrapper `wrap_pack(x) = pack(x)` when called with State(io).
    let mut b = ModuleBuilder::new();
    let (fid, r, ps) = b.begin_function(
        interner.intern("trans_poly_viol"),
        &[ParamSpec::new(st_io.clone())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (pf, pr, pp) = b.begin_function(
        interner.intern("pack2"),
        &[ParamSpec::new(unk.clone())],
        false,
        sp(),
    )?;
    let (_, tup) = b.emit_prim(pr, PrimOp::TupleMake, &[pp[0], pp[0]], unk.clone(), sp())?;
    b.set_region_results(pr, &[tup])?;
    let (wf, wr, wp) = b.begin_function(
        interner.intern("wrap_pack"),
        &[ParamSpec::new(unk.clone())],
        false,
        sp(),
    )?;
    let (_, wo) = b.emit_apply(
        wr,
        ApplyTarget::Direct(pf),
        &[wp[0]],
        std::slice::from_ref(&unk),
        sp(),
    )?;
    b.set_region_results(wr, &[wo[0]])?;
    let (gb, gbp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    let (_, call_w) = b.emit_apply(
        gb,
        ApplyTarget::Direct(wf),
        &[gbp[0]],
        std::slice::from_ref(&unk),
        sp(),
    )?;
    b.set_region_results(gb, &[call_w[0]])?;
    let (_, ctrue) = b.emit_const(r, ConstVal::Bool(true), bool_f, sp())?;
    let (_, go) = b.emit_gamma(r, ctrue, &[ps[0]], &[gb], std::slice::from_ref(&unk), sp())?;
    b.set_region_results(r, &[go[0]])?;
    assert_port_reason(b, "data primitives");

    // 5. `TrmcHoleOp::{FrameStackCapture, ReverseReconstruct}` codec roundtrip in `reuse_loop.rs`.
    let plan = ReuseLoopPlan {
        reuse_sites: Vec::new(),
        trmc_funcs: vec![TrmcLoweredFunc {
            func: FuncId(0),
            theta_node: zed_zir::NodeId(0),
            constructor_layout: ReuseLayout::Range,
            hole_field_index: 0,
            zero_init_op: TrmcHoleOp::FrameStackCapture,
            write_hole_op: TrmcHoleOp::ReverseReconstruct,
            abort_drop_safe: true,
        }],
        func_escapes: Vec::new(),
        closure_sites: Vec::new(),
        stats: ReuseLoopStats {
            trmc_lowered_funcs: 1,
            ..ReuseLoopStats::default()
        },
        digest: zed_hash::Digest::ZERO,
    };
    let bytes = encode_reuse_loop_plan(&plan);
    let decoded = decode_reuse_loop_plan(&bytes)?;
    assert_eq!(decoded, plan);

    // Keep unused helper parameter quiet if needed.
    let _ = (ValueId(0), RegionId(0), int_f);
    Ok(())
}

fn mk_fn_params(
    interner: &mut Interner,
    name: &str,
    params: &[EdgeFact],
) -> Result<(ModuleBuilder, FuncId, RegionId, Vec<ValueId>), ZirError> {
    let specs: Vec<ParamSpec> = params.iter().cloned().map(ParamSpec::new).collect();
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(interner.intern(name), &specs, true, sp())?;
    b.set_entry(fid);
    Ok((b, fid, rid, ps))
}

#[test]
fn r7_a04_pt3_n1_parametric_polymorphic_call_sites_and_controls() -> TestRes {
    let mut interner = Interner::new();
    let p_io = interner.intern("io");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let unk = EdgeFact::unknown();

    // 1. Positive (A04 Pt 3 / R7-N1): id_unk(State(io)) + id_unk(Int) + Add(r2, r2) PASSES!
    for pack_state_out in [false, true] {
        let (mut b, _, r, ps) = mk_fn_params(
            &mut interner,
            "poly_id_two_sites",
            &[st_io.clone(), int_f.clone()],
        )?;
        let (id_fid, id_r, id_ps) = b.begin_function(
            interner.intern("id_unk"),
            &[ParamSpec::new(unk.clone())],
            false,
            sp(),
        )?;
        b.set_region_results(id_r, &[id_ps[0]])?;
        let (_, r1) = b.emit_apply(
            r,
            ApplyTarget::Direct(id_fid),
            &[ps[0]],
            std::slice::from_ref(&unk),
            sp(),
        )?;
        let (_, r2) = b.emit_apply(
            r,
            ApplyTarget::Direct(id_fid),
            &[ps[1]],
            std::slice::from_ref(&unk),
            sp(),
        )?;
        let (_, sum) = b.emit_prim(r, PrimOp::Add, &[r2[0], r2[0]], int_f.clone(), sp())?;
        if pack_state_out {
            let (_, bad) = b.emit_prim(r, PrimOp::Add, &[r1[0], r1[0]], unk.clone(), sp())?;
            b.set_region_results(r, &[bad, sum])?;
            assert_port_reason(b, "data primitives");
        } else {
            b.set_region_results(r, &[r1[0], sum])?;
            validate_module(&b.finish())?;
        }
    }

    // 2. Known-Lambda polymorphic identity called with State(io) and Int independently.
    let (mut b, _, r, ps) = mk_fn_params(
        &mut interner,
        "poly_lam_two_sites",
        &[st_io.clone(), int_f.clone()],
    )?;
    let (lb, lps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(lb, &[lps[0]])?;
    let (_, lam) = b.emit_lambda(r, lb, 1, 1, &[], unk.clone(), sp())?;
    let (_, r1) = b.emit_apply(
        r,
        ApplyTarget::Indirect,
        &[lam, ps[0]],
        std::slice::from_ref(&unk),
        sp(),
    )?;
    let (_, r2) = b.emit_apply(
        r,
        ApplyTarget::Indirect,
        &[lam, ps[1]],
        std::slice::from_ref(&unk),
        sp(),
    )?;
    let (_, sum) = b.emit_prim(r, PrimOp::Add, &[r2[0], r2[0]], int_f.clone(), sp())?;
    b.set_region_results(r, &[r1[0], sum])?;
    validate_module(&b.finish())?;

    // 3. Mutual recursion SCC polymorphic identity (f <-> g) called with State(io) and Int cleanly.
    let (mut b, _, r, ps) = mk_fn_params(
        &mut interner,
        "poly_mutual_scc",
        &[st_io.clone(), int_f.clone(), EdgeFact::typed(ZirType::Bool)],
    )?;
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (f_id, fr, fps) = b.begin_function(
        interner.intern("mut_f"),
        &[ParamSpec::new(bool_f.clone()), ParamSpec::new(unk.clone())],
        false,
        sp(),
    )?;
    let (g_id, gr, gps) = b.begin_function(
        interner.intern("mut_g"),
        &[ParamSpec::new(bool_f.clone()), ParamSpec::new(unk.clone())],
        false,
        sp(),
    )?;
    let (fb0, fbp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(fb0, &[fbp0[0]])?;
    let (fb1, fbp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    let (_, cf) = b.emit_const(fb1, ConstVal::Bool(false), bool_f.clone(), sp())?;
    let (_, gcall) = b.emit_apply(
        fb1,
        ApplyTarget::Direct(g_id),
        &[cf, fbp1[0]],
        std::slice::from_ref(&unk),
        sp(),
    )?;
    b.set_region_results(fb1, &[gcall[0]])?;
    let (_, fg) = b.emit_gamma(
        fr,
        fps[0],
        &[fps[1]],
        &[fb0, fb1],
        std::slice::from_ref(&unk),
        sp(),
    )?;
    b.set_region_results(fr, &[fg[0]])?;

    let (gb0, gbp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(gb0, &[gbp0[0]])?;
    let (gb1, gbp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    let (_, cf2) = b.emit_const(gb1, ConstVal::Bool(false), bool_f, sp())?;
    let (_, fcall) = b.emit_apply(
        gb1,
        ApplyTarget::Direct(f_id),
        &[cf2, gbp1[0]],
        std::slice::from_ref(&unk),
        sp(),
    )?;
    b.set_region_results(gb1, &[fcall[0]])?;
    let (_, gg) = b.emit_gamma(
        gr,
        gps[0],
        &[gps[1]],
        &[gb0, gb1],
        std::slice::from_ref(&unk),
        sp(),
    )?;
    b.set_region_results(gr, &[gg[0]])?;

    let (_, r1) = b.emit_apply(
        r,
        ApplyTarget::Direct(f_id),
        &[ps[2], ps[0]],
        std::slice::from_ref(&unk),
        sp(),
    )?;
    let (_, r2) = b.emit_apply(
        r,
        ApplyTarget::Direct(f_id),
        &[ps[2], ps[1]],
        std::slice::from_ref(&unk),
        sp(),
    )?;
    let (_, sum) = b.emit_prim(r, PrimOp::Add, &[r2[0], r2[0]], int_f, sp())?;
    b.set_region_results(r, &[r1[0], sum])?;
    validate_module(&b.finish())?;
    Ok(())
}

#[test]
fn r7_round1_theta_poly_unit_forging_and_nested_lambda_outer_refs() -> TestRes {
    let mut interner = Interner::new();
    let p_io = interner.intern("io");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unit_f = EdgeFact::typed(ZirType::Unit);
    let unk = EdgeFact::unknown();

    // 1a. Polymorphic `forge_state() -> Unknown` using `Theta(init=[Const(Unit)]) |p0: Unknown| { (false, p0) }`:
    // rejected with MSG_BAD_IN when called expecting State(io), allowed when called expecting Int.
    for expect_state in [false, true] {
        let mut b = ModuleBuilder::new();
        let (ff, fr, _) = b.begin_function(interner.intern("forge_state"), &[], false, sp())?;
        let (_, u) = b.emit_const(fr, ConstVal::Unit, unit_f.clone(), sp())?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(unk.clone())])?;
        let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp())?;
        b.set_region_results(tb, &[cf, tp[0]])?;
        let (_, th) = b.emit_theta(fr, tb, &[u], std::slice::from_ref(&unk), sp())?;
        b.set_region_results(fr, &[th[0]])?;

        let (mf, mr, _) = b.begin_function(interner.intern("main_forge"), &[], true, sp())?;
        b.set_entry(mf);
        let out_ty = if expect_state {
            st_io.clone()
        } else {
            int_f.clone()
        };
        let (_, c1) = b.emit_apply(
            mr,
            ApplyTarget::Direct(ff),
            &[],
            std::slice::from_ref(&out_ty),
            sp(),
        )?;
        if expect_state {
            let (_, c2) = b.emit_apply(
                mr,
                ApplyTarget::Direct(ff),
                &[],
                std::slice::from_ref(&st_io),
                sp(),
            )?;
            let (_, k1) = b.emit_const(mr, ConstVal::Int(Int::from(1)), int_f.clone(), sp())?;
            let (_, p1) = b.emit_port_call(
                mr,
                p_io,
                PortOp::Push,
                &[c1[0], k1],
                std::slice::from_ref(&st_io),
                sp(),
            )?;
            let (_, p2) = b.emit_port_call(
                mr,
                p_io,
                PortOp::Push,
                &[c2[0], k1],
                std::slice::from_ref(&st_io),
                sp(),
            )?;
            b.set_region_results(mr, &[p1[0], p2[0]])?;
            assert_port_reason(b, "input 0");
        } else {
            b.set_region_results(mr, &[c1[0]])?;
            validate_module(&b.finish())?;
        }
    }

    // 1b. Polymorphic `leak_unit() -> Unknown` consuming iter-0 `Unit` inside `Theta`:
    // rejected with MSG_BAD_IN for State(io), allowed for Int; unused `Unit` overwritten
    // by a fresh `State(io)` from a non-minting source allowed without feeding `Const(Int 0)`
    // into a `State` slot.
    for use_state in [false, true] {
        let mut b = ModuleBuilder::new();
        let (id_f, id_r, id_p) = b.begin_function(
            interner.intern("id_u"),
            &[ParamSpec::new(unk.clone())],
            false,
            sp(),
        )?;
        b.set_region_results(id_r, &[id_p[0]])?;
        let (lf, lr, _) = b.begin_function(interner.intern("leak_unit"), &[], false, sp())?;
        let (_, u) = b.emit_const(lr, ConstVal::Unit, unit_f.clone(), sp())?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(unk.clone())])?;
        let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp())?;
        let (_, id_o) = b.emit_apply(
            tb,
            ApplyTarget::Direct(id_f),
            &[tp[0]],
            std::slice::from_ref(&unk),
            sp(),
        )?;
        b.set_region_results(tb, &[cf, id_o[0]])?;
        let (_, th) = b.emit_theta(lr, tb, &[u], std::slice::from_ref(&unk), sp())?;
        b.set_region_results(lr, &[th[0]])?;
        let (mf, mr, _) = b.begin_function(interner.intern("main_leak"), &[], true, sp())?;
        b.set_entry(mf);
        let out_ty = if use_state {
            st_io.clone()
        } else {
            int_f.clone()
        };
        let (_, o) = b.emit_apply(
            mr,
            ApplyTarget::Direct(lf),
            &[],
            std::slice::from_ref(&out_ty),
            sp(),
        )?;
        b.set_region_results(mr, &[o[0]])?;
        if use_state {
            assert_port_reason(b, "input 0");
        } else {
            validate_module(&b.finish())?;
        }
    }

    // 1c. Positive control: unused `Unit` init overwritten by fresh `State(io)` from
    // an opaque producer (zero RootPort double-minting in a loop, zero Int-0 forging) -> Ok.
    let fn_gen_st = EdgeFact::typed(ZirType::Function {
        params: Vec::new(),
        results: vec![ZirType::State(p_io)],
    });
    let (mut b, _, mr, mp) = mk_fn_params(
        &mut interner,
        "main_overwrite_ok",
        std::slice::from_ref(&fn_gen_st),
    )?;
    let (_, u_init) = b.emit_const(mr, ConstVal::Unit, unit_f, sp())?;
    let (tb, _) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(unk.clone())])?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp())?;
    let (_, fresh) = b.emit_apply(
        tb,
        ApplyTarget::Indirect,
        &[mp[0]],
        std::slice::from_ref(&st_io),
        sp(),
    )?;
    b.set_region_results(tb, &[cf, fresh[0]])?;
    let (_, th) = b.emit_theta(mr, tb, &[u_init], std::slice::from_ref(&unk), sp())?;
    b.set_region_results(mr, &[th[0]])?;
    validate_module(&b.finish())?;

    // 2a. Nested Lambda (`lam1 -> lam2`) referencing outer `Unknown`-turned-`State` in concrete `main` -> MSG_LAM_OUTER.
    let (mut b, _, mr, ps) = mk_fn_params(
        &mut interner,
        "nested_lam_concrete",
        std::slice::from_ref(&st_io),
    )?;
    let (id_f, id_r, id_p) = b.begin_function(
        interner.intern("id_nl"),
        &[ParamSpec::new(unk.clone())],
        false,
        sp(),
    )?;
    b.set_region_results(id_r, &[id_p[0]])?;
    let (_, s_unk) = b.emit_apply(
        mr,
        ApplyTarget::Direct(id_f),
        &[ps[0]],
        std::slice::from_ref(&unk),
        sp(),
    )?;
    let fn_st = EdgeFact::typed(ZirType::Function {
        params: Vec::new(),
        results: vec![ZirType::State(p_io)],
    });
    let fn_fn_st = EdgeFact::typed(ZirType::Function {
        params: Vec::new(),
        results: vec![fn_st.ty.clone()],
    });
    let (l1b, _) = b.create_region(RegionKind::Lambda, &[])?;
    let (l2b, _) = b.create_region(RegionKind::Lambda, &[])?;
    b.set_region_results(l2b, &[s_unk[0]])?;
    let (_, l2) = b.emit_lambda(l1b, l2b, 0, 1, &[], fn_st.clone(), sp())?;
    b.set_region_results(l1b, &[l2])?;
    let (_, l1) = b.emit_lambda(mr, l1b, 0, 1, &[], fn_fn_st, sp())?;
    let (_, l2a) = b.emit_apply(
        mr,
        ApplyTarget::Indirect,
        &[l1],
        std::slice::from_ref(&fn_st),
        sp(),
    )?;
    let (_, l2b_v) = b.emit_apply(
        mr,
        ApplyTarget::Indirect,
        &[l1],
        std::slice::from_ref(&fn_st),
        sp(),
    )?;
    let (_, s1) = b.emit_apply(
        mr,
        ApplyTarget::Indirect,
        &[l2a[0]],
        std::slice::from_ref(&st_io),
        sp(),
    )?;
    let (_, s2) = b.emit_apply(
        mr,
        ApplyTarget::Indirect,
        &[l2b_v[0]],
        std::slice::from_ref(&st_io),
        sp(),
    )?;
    b.set_region_results(mr, &[s1[0], s2[0]])?;
    assert_port_reason(b, "captured outer");

    // 2b. Nested Lambda (`lam1 -> lam2`) inside polymorphic `f(x: Unknown)`:
    // rejected with MSG_LAM_OUTER when called with State(io), allowed when called with Int.
    for use_state in [false, true] {
        let (mut b, mr, arg, _) =
            mk_poly_caller(&mut interner, "nested_lam_poly", use_state, p_io)?;
        let (hf, hr, hp) = b.begin_function(
            interner.intern("h_nested_lam"),
            &[ParamSpec::new(unk.clone())],
            false,
            sp(),
        )?;
        let (l1b, _) = b.create_region(RegionKind::Lambda, &[])?;
        let (l2b, _) = b.create_region(RegionKind::Lambda, &[])?;
        b.set_region_results(l2b, &[hp[0]])?;
        let (_, l2) = b.emit_lambda(l1b, l2b, 0, 1, &[], unk.clone(), sp())?;
        b.set_region_results(l1b, &[l2])?;
        let (_, l1) = b.emit_lambda(hr, l1b, 0, 1, &[], unk.clone(), sp())?;
        b.set_region_results(hr, &[l1])?;
        let (_, o) = b.emit_apply(
            mr,
            ApplyTarget::Direct(hf),
            &[arg],
            std::slice::from_ref(&unk),
            sp(),
        )?;
        b.set_region_results(mr, &[o[0]])?;
        if use_state {
            assert_port_reason(b, "captured outer");
        } else {
            validate_module(&b.finish())?;
        }
    }
    Ok(())
}
