#![forbid(unsafe_code)]
//! Round-8 `#1077` regressions for `R8-B1` (escaping lambdas and opaque
//! `Indirect` `Apply` explicit `Function`-type state matching across
//! `validate_module`, `decode_text`, and `decode_binary`), `R8-B3`
//! (known-lambda `Indirect` instantiation), and dedicated `MSG_GAMMA_PRED`.

use std::error::Error;
use std::slice::from_ref;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PortOp, PrimOp, RegionKind,
    ZirError, ZirModule, ZirType, decode_binary, decode_text, encode_binary, encode_text,
    validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

/// Builds `main(arg) { o = (|p| p)(arg); gamma(o) { 0 } }`.
fn build_known_identity_into_predicate(
    interner: &mut Interner,
    arg_ty: ZirType,
) -> Result<ModuleBuilder, ZirError> {
    let int_f = EdgeFact::typed(ZirType::Int);
    let unk = EdgeFact::unknown();
    let mut b = ModuleBuilder::new();
    let (mf, mr, mp) = b.begin_function(
        interner.intern("main"),
        &[ParamSpec::new(EdgeFact::typed(arg_ty))],
        true,
        sp(),
    )?;
    b.set_entry(mf);
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(lb, &[lp[0]])?;
    let (_, lam) = b.emit_lambda(mr, lb, 1, 1, &[], unk.clone(), sp())?;
    let (_, o) = b.emit_apply(
        mr,
        ApplyTarget::Indirect,
        &[lam, mp[0]],
        std::slice::from_ref(&unk),
        sp(),
    )?;
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c0) = b.emit_const(g0, ConstVal::Int(Int::from(0)), int_f.clone(), sp())?;
    b.set_region_results(g0, &[c0])?;
    let (_, go) = b.emit_gamma(mr, o[0], &[], &[g0], std::slice::from_ref(&int_f), sp())?;
    b.set_region_results(mr, &[go[0]])?;
    Ok(b)
}

#[test]
fn r8_known_identity_lambda_carries_state_into_gamma_predicate() -> TestRes {
    let mut interner = Interner::new();
    let p_io = interner.intern("io");
    let res = validate_module(
        &build_known_identity_into_predicate(&mut interner, ZirType::State(p_io))?.finish(),
    );
    assert!(
        matches!(
            &res,
            Err(ZirError::PortStateViolation { reason, .. }) if reason.contains("gamma predicate")
        ),
        "state routed through a known identity lambda must not be usable as a Gamma predicate, got {res:?}"
    );

    // Positive control: the same module with a `Bool` argument is valid.
    validate_module(&build_known_identity_into_predicate(&mut interner, ZirType::Bool)?.finish())?;
    Ok(())
}

fn assert_rejected_all_three(m: &ZirModule, interner: &Interner, label: &str) -> TestRes {
    let v_res = validate_module(m);
    assert!(
        matches!(v_res, Err(ZirError::PortStateViolation { .. })),
        "{label}: validate_module must reject with PortStateViolation, got {v_res:?}"
    );
    let txt = encode_text(m, interner)?;
    let mut i_txt = Interner::new();
    assert!(
        decode_text(&txt, &mut i_txt).is_err(),
        "{label}: decode_text must reject"
    );
    let bin = encode_binary(m, interner)?;
    let mut i_bin = Interner::new();
    assert!(
        decode_binary(&bin, &mut i_bin).is_err(),
        "{label}: decode_binary must reject"
    );
    Ok(())
}

/// Modes 0–3 from the escaping-lambda soundness probe:
/// - mode 0 (control): dup lambda applied directly to `State(io)`
/// - mode 1: dup lambda passed to `hof(f, s: State)` applying `f(s)`
/// - mode 2: dup lambda passed through `id(f)` then applied to `State(io)`
/// - mode 3: `(p: State) -> push(p, 7)` passed to `hof(f, n: Int)` returning `State(io)`
fn build_escape_mode(i: &mut Interner, mode: u8, fn_typed: bool) -> Result<ZirModule, ZirError> {
    let p_io = i.intern("io");
    let st = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let unk = EdgeFact::unknown();
    let fn_f = if fn_typed {
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Unknown],
            results: vec![ZirType::Unknown, ZirType::Unknown],
        })
    } else {
        unk.clone()
    };
    let mut b = ModuleBuilder::new();
    let main_p = if mode == 3 { int_f.clone() } else { st.clone() };
    let (mf, mr, mp) = b.begin_function(i.intern("main"), &[ParamSpec::new(main_p)], true, sp())?;
    b.set_entry(mf);
    if mode == 3 {
        let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(st.clone())])?;
        let (_, k) = b.emit_const(lb, ConstVal::Int(Int::from(7)), int_f.clone(), sp())?;
        let (_, so) = b.emit_port_call(
            lb,
            p_io,
            PortOp::Push,
            &[lp[0], k],
            std::slice::from_ref(&st),
            sp(),
        )?;
        b.set_region_results(lb, &[so[0]])?;
        let lam_f = if fn_typed {
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Unknown],
                results: vec![ZirType::Unknown],
            })
        } else {
            unk.clone()
        };
        let (_, lam) = b.emit_lambda(mr, lb, 1, 1, &[], lam_f.clone(), sp())?;
        let (hf, hr, hp) = b.begin_function(
            i.intern("hof"),
            &[ParamSpec::new(lam_f), ParamSpec::new(int_f)],
            false,
            sp(),
        )?;
        let (_, o) = b.emit_apply(
            hr,
            ApplyTarget::Indirect,
            &[hp[0], hp[1]],
            std::slice::from_ref(&st),
            sp(),
        )?;
        b.set_region_results(hr, &[o[0]])?;
        let (_, mo) = b.emit_apply(
            mr,
            ApplyTarget::Direct(hf),
            &[lam, mp[0]],
            std::slice::from_ref(&st),
            sp(),
        )?;
        b.set_region_results(mr, &[mo[0]])?;
        return Ok(b.finish());
    }
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(lb, &[lp[0], lp[0]])?;
    let (_, lam) = b.emit_lambda(mr, lb, 1, 2, &[], fn_f.clone(), sp())?;
    match mode {
        0 => {
            let (_, o) = b.emit_apply(
                mr,
                ApplyTarget::Indirect,
                &[lam, mp[0]],
                &[st.clone(), st],
                sp(),
            )?;
            b.set_region_results(mr, &[o[0], o[1]])?;
        }
        1 => {
            let (hf, hr, hp) = b.begin_function(
                i.intern("hof"),
                &[ParamSpec::new(fn_f), ParamSpec::new(st.clone())],
                false,
                sp(),
            )?;
            let (_, o) = b.emit_apply(
                hr,
                ApplyTarget::Indirect,
                &[hp[0], hp[1]],
                &[st.clone(), st.clone()],
                sp(),
            )?;
            b.set_region_results(hr, &[o[0], o[1]])?;
            let (_, mo) = b.emit_apply(
                mr,
                ApplyTarget::Direct(hf),
                &[lam, mp[0]],
                &[st.clone(), st],
                sp(),
            )?;
            b.set_region_results(mr, &[mo[0], mo[1]])?;
        }
        _ => {
            let (idf, idr, idp) =
                b.begin_function(i.intern("id"), &[ParamSpec::new(unk)], false, sp())?;
            b.set_region_results(idr, &[idp[0]])?;
            let (_, f2) = b.emit_apply(
                mr,
                ApplyTarget::Direct(idf),
                &[lam],
                std::slice::from_ref(&fn_f),
                sp(),
            )?;
            let (_, o) = b.emit_apply(
                mr,
                ApplyTarget::Indirect,
                &[f2[0], mp[0]],
                &[st.clone(), st],
                sp(),
            )?;
            b.set_region_results(mr, &[o[0], o[1]])?;
        }
    }
    Ok(b.finish())
}

#[test]
fn r8_b1_escaping_lambda_modes_0_to_3_and_typed_hof_forgeries_rejected_all_three() -> TestRes {
    for fn_typed in [false, true] {
        for mode in 0..4u8 {
            let mut interner = Interner::new();
            let m = build_escape_mode(&mut interner, mode, fn_typed)?;
            assert_rejected_all_three(&m, &interner, &format!("fn_typed={fn_typed} mode={mode}"))?;
        }
    }

    // Mode 1c: untyped dup lambda passed into explicitly `Function{[State]->[State,State]}` HOF.
    let mut interner = Interner::new();
    let p_io = interner.intern("io");
    let st = EdgeFact::typed(ZirType::State(p_io));
    let unk = EdgeFact::unknown();
    let fn_dup_st = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::State(p_io)],
        results: vec![ZirType::State(p_io), ZirType::State(p_io)],
    });
    let mut b = ModuleBuilder::new();
    let (mf, mr, mp) = b.begin_function(
        interner.intern("main"),
        &[ParamSpec::new(st.clone())],
        true,
        sp(),
    )?;
    b.set_entry(mf);
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(lb, &[lp[0], lp[0]])?;
    let (_, lam) = b.emit_lambda(mr, lb, 1, 2, &[], unk.clone(), sp())?;
    let (hf, hr, hp) = b.begin_function(
        interner.intern("hof_typed"),
        &[ParamSpec::new(fn_dup_st), ParamSpec::new(st.clone())],
        false,
        sp(),
    )?;
    let (_, o) = b.emit_apply(
        hr,
        ApplyTarget::Indirect,
        &[hp[0], hp[1]],
        &[st.clone(), st.clone()],
        sp(),
    )?;
    b.set_region_results(hr, &[o[0], o[1]])?;
    let (_, mo) = b.emit_apply(
        mr,
        ApplyTarget::Direct(hf),
        &[lam, mp[0]],
        &[st.clone(), st.clone()],
        sp(),
    )?;
    b.set_region_results(mr, &[mo[0], mo[1]])?;
    assert_rejected_all_three(
        &b.finish(),
        &interner,
        "mode_1c_untyped_dup_into_fn_state_hof",
    )?;

    // Mode 3b: concrete stateful lambda `(p: State) -> push(p, 7)` escaping with `Unknown` type
    // (even without an opaque call) MUST be rejected, and `Function{[State]->[Unknown]}` too.
    for lam_f in [
        unk.clone(),
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::State(p_io)],
            results: vec![ZirType::Unknown],
        }),
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::State(p_io), ZirType::Int],
            results: vec![ZirType::State(p_io)],
        }),
    ] {
        let mut b3 = ModuleBuilder::new();
        let int_f = EdgeFact::typed(ZirType::Int);
        let (mf, mr, _) = b3.begin_function(interner.intern("main"), &[], true, sp())?;
        b3.set_entry(mf);
        let (lb, lp) = b3.create_region(RegionKind::Lambda, &[ParamSpec::new(st.clone())])?;
        let (_, k) = b3.emit_const(lb, ConstVal::Int(Int::from(7)), int_f, sp())?;
        let (_, so) = b3.emit_port_call(
            lb,
            p_io,
            PortOp::Push,
            &[lp[0], k],
            std::slice::from_ref(&st),
            sp(),
        )?;
        b3.set_region_results(lb, &[so[0]])?;
        let (_, lam) = b3.emit_lambda(mr, lb, 1, 1, &[], lam_f, sp())?;
        b3.set_region_results(mr, &[lam])?;
        assert_rejected_all_three(&b3.finish(), &interner, "mode_3b_escaping_state_lambda")?;
    }

    // Positive controls:
    // (a) Concrete `Function{[State(io)] -> [State(io)]}` escaping lambda passed to matching HOF.
    // (b) Untyped pure non-port lambda `|x: Unknown| x + 1` escaping via HOF in a port-state module.
    let int_f = EdgeFact::typed(ZirType::Int);
    let fn_st = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::State(p_io)],
        results: vec![ZirType::State(p_io)],
    });
    let mut bp = ModuleBuilder::new();
    let (mf, mr, mp) = bp.begin_function(
        interner.intern("main"),
        &[ParamSpec::new(st.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp(),
    )?;
    bp.set_entry(mf);
    let (lb_st, lp_st) = bp.create_region(RegionKind::Lambda, &[ParamSpec::new(st.clone())])?;
    let (_, k7) = bp.emit_const(lb_st, ConstVal::Int(Int::from(7)), int_f.clone(), sp())?;
    let (_, pushed) = bp.emit_port_call(
        lb_st,
        p_io,
        PortOp::Push,
        &[lp_st[0], k7],
        std::slice::from_ref(&st),
        sp(),
    )?;
    bp.set_region_results(lb_st, &[pushed[0]])?;
    let (_, lam_st) = bp.emit_lambda(mr, lb_st, 1, 1, &[], fn_st.clone(), sp())?;
    let (hf_st, hr_st, hp_st) = bp.begin_function(
        interner.intern("hof_st"),
        &[ParamSpec::new(fn_st), ParamSpec::new(st.clone())],
        false,
        sp(),
    )?;
    let (_, ho_st) = bp.emit_apply(
        hr_st,
        ApplyTarget::Indirect,
        &[hp_st[0], hp_st[1]],
        std::slice::from_ref(&st),
        sp(),
    )?;
    bp.set_region_results(hr_st, &[ho_st[0]])?;
    let (_, st_out) = bp.emit_apply(
        mr,
        ApplyTarget::Direct(hf_st),
        &[lam_st, mp[0]],
        std::slice::from_ref(&st),
        sp(),
    )?;

    let (lb_int, lp_int) = bp.create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])?;
    let (_, k1) = bp.emit_const(lb_int, ConstVal::Int(Int::from(1)), int_f.clone(), sp())?;
    let (_, inc) = bp.emit_prim(lb_int, PrimOp::Add, &[lp_int[0], k1], int_f.clone(), sp())?;
    bp.set_region_results(lb_int, &[inc])?;
    let (_, lam_int) = bp.emit_lambda(mr, lb_int, 1, 1, &[], unk.clone(), sp())?;
    let (hf_int, hr_int, hp_int) = bp.begin_function(
        interner.intern("hof_int"),
        &[ParamSpec::new(unk), ParamSpec::new(int_f.clone())],
        false,
        sp(),
    )?;
    let (_, ho_int) = bp.emit_apply(
        hr_int,
        ApplyTarget::Indirect,
        &[hp_int[0], hp_int[1]],
        std::slice::from_ref(&int_f),
        sp(),
    )?;
    bp.set_region_results(hr_int, &[ho_int[0]])?;
    let (_, int_out) = bp.emit_apply(
        mr,
        ApplyTarget::Direct(hf_int),
        &[lam_int, mp[1]],
        std::slice::from_ref(&int_f),
        sp(),
    )?;
    bp.set_region_results(mr, &[st_out[0], int_out[0]])?;
    let m_ok = bp.finish();
    validate_module(&m_ok)?;
    let txt = encode_text(&m_ok, &interner)?;
    let mut i2 = Interner::new();
    decode_text(&txt, &mut i2)?;
    let bin = encode_binary(&m_ok, &interner)?;
    let mut i3 = Interner::new();
    decode_binary(&bin, &mut i3)?;
    Ok(())
}

#[test]
fn r8_state_fn_transfer_theta_and_poly_else_rejection_guards() -> TestRes {
    let mut interner = Interner::new();
    let p_io = interner.intern("io");
    let err_a = interner.intern("err");
    let st = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk = EdgeFact::unknown();
    let fn_st = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::State(p_io)],
        results: vec![ZirType::State(p_io)],
    });
    let fn_int = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let fn_ho_int = EdgeFact::typed(ZirType::Function {
        params: vec![fn_int.ty.clone()],
        results: vec![ZirType::Int],
    });

    // 1. Prim producing stateful Function type -> rejected.
    {
        let mut b = ModuleBuilder::new();
        let (f, r, _) = b.begin_function(interner.intern("p"), &[], true, sp())?;
        b.set_entry(f);
        let (_, bad) = b.emit_prim(r, PrimOp::TupleMake, &[], fn_st.clone(), sp())?;
        b.set_region_results(r, &[bad])?;
        assert!(matches!(
            validate_module(&b.finish()),
            Err(ZirError::PortStateViolation { .. })
        ));
    }
    // 2. LoadParam casting stateful Function to Unknown -> rejected.
    {
        let mut b = ModuleBuilder::new();
        let (f, r, _) = b.begin_function(
            interner.intern("lp"),
            &[ParamSpec::new(fn_st.clone())],
            true,
            sp(),
        )?;
        b.set_entry(f);
        let (_, bad) = b.emit_load_param(r, 0, unk.clone(), sp())?;
        b.set_region_results(r, &[bad])?;
        assert!(matches!(
            validate_module(&b.finish()),
            Err(ZirError::PortStateViolation { .. })
        ));
    }
    // 3. Lambda capture casting stateful Function to Unknown -> rejected.
    {
        let mut b = ModuleBuilder::new();
        let (f, r, ps) = b.begin_function(
            interner.intern("lc"),
            &[ParamSpec::new(fn_st.clone())],
            true,
            sp(),
        )?;
        b.set_entry(f);
        let (lb, lp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(unk.clone())],
        )?;
        b.set_region_results(lb, &[lp[0]])?;
        let (_, lv) = b.emit_lambda(r, lb, 1, 1, &[ps[0]], fn_int.clone(), sp())?;
        b.set_region_results(r, &[lv])?;
        assert!(matches!(
            validate_module(&b.finish()),
            Err(ZirError::PortStateViolation { .. })
        ));
    }
    // 4. Gamma fwd/out mismatching stateful Function -> rejected.
    for out_mismatch in [false, true] {
        let mut b = ModuleBuilder::new();
        let (f, r, ps) = b.begin_function(
            interner.intern("gm"),
            &[
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(fn_st.clone()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(f);
        let p_ty = if out_mismatch {
            fn_st.clone()
        } else {
            unk.clone()
        };
        let o_ty = if out_mismatch {
            unk.clone()
        } else {
            fn_st.clone()
        };
        let (br0, bp0) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(p_ty.clone())])?;
        b.set_region_results(br0, &[bp0[0]])?;
        let (br1, bp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(p_ty)])?;
        b.set_region_results(br1, &[bp1[0]])?;
        let (_, go) = b.emit_gamma(r, ps[0], &[ps[1]], &[br0, br1], &[o_ty], sp())?;
        b.set_region_results(r, &[go[0]])?;
        assert!(matches!(
            validate_module(&b.finish()),
            Err(ZirError::PortStateViolation { .. })
        ));
    }
    // 5. Theta back-edge returning Int into State-typed loop param & fn_st back-edge mismatch.
    for fn_mode in [false, true] {
        let mut b = ModuleBuilder::new();
        let p0_f = if fn_mode { fn_st.clone() } else { st.clone() };
        let (f, r, ps) = b.begin_function(
            interner.intern("th"),
            &[
                ParamSpec::new(p0_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(unk.clone()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(f);
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(p0_f.clone())])?;
        let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp())?;
        let ret = if fn_mode { ps[2] } else { ps[1] };
        let _ = tp;
        b.set_region_results(tb, &[cf, ret])?;
        let (_, to) = b.emit_theta(r, tb, &[ps[0]], &[p0_f], sp())?;
        b.set_region_results(r, &[to[0]])?;
        assert!(matches!(
            validate_module(&b.finish()),
            Err(ZirError::PortStateViolation { .. })
        ));
    }
    // 6. Opaque indirect apply passing fn_st into fn_int slot + known-lambda bad sig.
    {
        let mut b = ModuleBuilder::new();
        let (f, r, ps) = b.begin_function(
            interner.intern("ho_mis"),
            &[ParamSpec::new(fn_ho_int), ParamSpec::new(fn_st.clone())],
            true,
            sp(),
        )?;
        b.set_entry(f);
        let (_, o) = b.emit_apply(
            r,
            ApplyTarget::Indirect,
            &[ps[0], ps[1]],
            std::slice::from_ref(&int_f),
            sp(),
        )?;
        b.set_region_results(r, &[o[0]])?;
        assert!(matches!(
            validate_module(&b.finish()),
            Err(ZirError::PortStateViolation { .. })
        ));
    }
    // 7. Same-SCC direct apply & cross-SCC summary apply fn_st mismatch + known-lambda sig mismatch.
    for mode in 0..3u8 {
        let mut b = ModuleBuilder::new();
        let (h, hr, hp) = b.begin_function(
            interner.intern("h"),
            &[
                ParamSpec::new(if mode == 0 {
                    unk.clone()
                } else {
                    fn_st.clone()
                }),
                ParamSpec::new(st.clone()),
            ],
            false,
            sp(),
        )?;
        let (f, r, ps) = b.begin_function(
            interner.intern("m"),
            &[ParamSpec::new(fn_st.clone()), ParamSpec::new(st.clone())],
            true,
            sp(),
        )?;
        b.set_entry(f);
        if mode == 2 {
            // Known lambda with declared `fn_int` applied to `State(io)`!
            b.set_region_results(hr, &[hp[0]])?;
            let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])?;
            b.set_region_results(lb, &[lp[0]])?;
            let (_, lv) = b.emit_lambda(r, lb, 1, 1, &[], fn_int.clone(), sp())?;
            let (_, o) = b.emit_apply(
                r,
                ApplyTarget::Indirect,
                &[lv, ps[1]],
                std::slice::from_ref(&unk),
                sp(),
            )?;
            b.set_region_results(r, &[o[0]])?;
        } else {
            if mode == 0 {
                let (_, _) = b.emit_apply(
                    hr,
                    ApplyTarget::Direct(f),
                    &[hp[0], hp[1]],
                    std::slice::from_ref(&unk),
                    sp(),
                )?;
            }
            b.set_region_results(hr, &[hp[0]])?;
            let (_, o) = b.emit_apply(
                r,
                ApplyTarget::Direct(h),
                &[ps[0], ps[1]],
                std::slice::from_ref(&unk),
                sp(),
            )?;
            b.set_region_results(r, &[o[0]])?;
        }
        assert!(matches!(
            validate_module(&b.finish()),
            Err(ZirError::PortStateViolation { .. })
        ));
    }
    // 8. Polymorphic ElseHandle returning poly param in body AND consuming in handler ->
    //    rejected when called with State(io) (exercises `linearity.rs` poly ElseHandle return path!).
    {
        let mut b = ModuleBuilder::new();
        let (hf, hr, hp) = b.begin_function(
            interner.intern("poly_else"),
            &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
            false,
            sp(),
        )?;
        let (eb, ep) = b.create_region(
            RegionKind::ElseBody,
            &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
        )?;
        b.set_region_results(eb, &[ep[0]])?;
        let (eh, ehp) = b.create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(err_a)))),
                ParamSpec::new(unk.clone()),
                ParamSpec::new(unk.clone()),
            ],
        )?;
        let (_, _) = b.emit_prim(eh, PrimOp::Add, &[ehp[1], ehp[2]], unk.clone(), sp())?;
        b.set_region_results(eh, &[ehp[1]])?;
        let (_, eo) = b.emit_else_handle(
            hr,
            eb,
            &[zed_zir::ElseArm {
                atom: err_a,
                handler: eh,
            }],
            None,
            &[hp[0], hp[1]],
            std::slice::from_ref(&unk),
            sp(),
        )?;
        b.set_region_results(hr, &[eo[0]])?;
        let (mf, mr, mp) = b.begin_function(
            interner.intern("main_else"),
            &[ParamSpec::new(st.clone()), ParamSpec::new(st.clone())],
            true,
            sp(),
        )?;
        b.set_entry(mf);
        let (_, mo) = b.emit_apply(
            mr,
            ApplyTarget::Direct(hf),
            &[mp[0], mp[1]],
            std::slice::from_ref(&st),
            sp(),
        )?;
        b.set_region_results(mr, &[mo[0]])?;
        assert!(matches!(
            validate_module(&b.finish()),
            Err(ZirError::PortStateViolation { .. })
        ));
    }
    Ok(())
}

/// Helper: emits `|p: State(io)| PortCall(io, Push, p, 7)` with the given lambda `EdgeFact`.
fn emit_push_state_lambda(
    b: &mut ModuleBuilder,
    mr: zed_zir::RegionId,
    p_io: zed_intern::SymId,
    lam_fact: EdgeFact,
) -> Result<zed_zir::ValueId, ZirError> {
    let st = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(st.clone())])?;
    let (_, k7) = b.emit_const(lb, ConstVal::Int(Int::from(7)), int_f, sp())?;
    let (_, so) = b.emit_port_call(
        lb,
        p_io,
        PortOp::Push,
        &[lp[0], k7],
        std::slice::from_ref(&st),
        sp(),
    )?;
    b.set_region_results(lb, &[so[0]])?;
    Ok(b.emit_lambda(mr, lb, 1, 1, &[], lam_fact, sp())?.1)
}

/// Helper: builds `u42: Union([State(io), Int])` via a legal mixed-union `Gamma` bridge.
fn emit_int42_as_mixed_union(
    b: &mut ModuleBuilder,
    rid: zed_zir::RegionId,
    u_fact: &EdgeFact,
) -> Result<zed_zir::ValueId, ZirError> {
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, cond) = b.emit_const(
        rid,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    let (_, k42) = b.emit_const(rid, ConstVal::Int(Int::from(42)), int_f.clone(), sp())?;
    let (gb, gp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f)])?;
    b.set_region_results(gb, &[gp[0]])?;
    Ok(
        b.emit_gamma(rid, cond, &[k42], &[gb], std::slice::from_ref(u_fact), sp())?
            .1[0],
    )
}

#[test]
fn r8_b1_f1_prim_pack_unpack_and_container_fn_state_rejected_all_three() -> TestRes {
    let mut interner = Interner::new();
    let p_io = interner.intern("io");
    let fn_st_ty = ZirType::Function {
        params: vec![ZirType::State(p_io)],
        results: vec![ZirType::State(p_io)],
    };
    let fn_st = EdgeFact::typed(fn_st_ty.clone());
    let unk = EdgeFact::unknown();
    let int_f = EdgeFact::typed(ZirType::Int);

    // 1. Exact F1 5-node exploit: TupleMake([v_lam]) -> TupleGet(0) -> Indirect(42).
    let mut b = ModuleBuilder::new();
    let (mf, mr, _) = b.begin_function(interner.intern("main"), &[], true, sp())?;
    b.set_entry(mf);
    let v_lam = emit_push_state_lambda(&mut b, mr, p_io, fn_st)?;
    let (_, v_tup) = b.emit_prim(mr, PrimOp::TupleMake, &[v_lam], unk.clone(), sp())?;
    let (_, v_fn) = b.emit_prim(mr, PrimOp::TupleGet(0), &[v_tup], unk.clone(), sp())?;
    let (_, k42) = b.emit_const(mr, ConstVal::Int(Int::from(42)), int_f, sp())?;
    let (_, out) = b.emit_apply(
        mr,
        ApplyTarget::Indirect,
        &[v_fn, k42],
        from_ref(&unk),
        sp(),
    )?;
    b.set_region_results(mr, &[out[0]])?;
    assert_rejected_all_three(&b.finish(), &interner, "f1_prim_pack_unpack_state_fn")?;

    // 2. Container-wrapped stateful Function passed into Prim(TupleGet(0)) across every container.
    let field = interner.intern("cb");
    for (tag, cty) in [
        ("tuple", ZirType::Tuple(vec![fn_st_ty.clone()])),
        ("record", ZirType::Record(vec![(field, fn_st_ty.clone())])),
        ("array", ZirType::Array(Box::new(fn_st_ty.clone()))),
        ("set", ZirType::Set(Box::new(fn_st_ty.clone()))),
        ("range", ZirType::Range(Box::new(fn_st_ty.clone()))),
        (
            "map",
            ZirType::Map(Box::new(ZirType::Int), Box::new(fn_st_ty.clone())),
        ),
        ("union", ZirType::Union(vec![fn_st_ty, ZirType::Int])),
    ] {
        let mut b = ModuleBuilder::new();
        let ps = [ParamSpec::new(EdgeFact::typed(cty))];
        let (mf, mr, mp) = b.begin_function(interner.intern("main"), &ps, true, sp())?;
        b.set_entry(mf);
        let (_, out) = b.emit_prim(mr, PrimOp::TupleGet(0), &[mp[0]], unk.clone(), sp())?;
        b.set_region_results(mr, &[out])?;
        assert_rejected_all_three(&b.finish(), &interner, &format!("f1_container_{tag}"))?;
    }
    Ok(())
}

#[test]
fn r8_b1_f2_unknown_callee_and_union_callee_indirect_apply_rejected_all_three() -> TestRes {
    let mut interner = Interner::new();
    let p_io = interner.intern("io");
    let st = EdgeFact::typed(ZirType::State(p_io));
    let unk = EdgeFact::unknown();
    let int_f = EdgeFact::typed(ZirType::Int);
    let fn_dup_st = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::State(p_io)],
        results: vec![ZirType::State(p_io), ZirType::State(p_io)],
    });
    let fn_st_ty = ZirType::Function {
        params: vec![ZirType::State(p_io)],
        results: vec![ZirType::State(p_io)],
    };
    let fn_st = EdgeFact::typed(fn_st_ty.clone());

    // 1. F2(a) Mode 1 state duplication: g: Unknown returns forged Function{[State]->[State,State]}.
    let mut b = ModuleBuilder::new();
    let ps = [
        ParamSpec::new(unk.clone()),
        ParamSpec::new(unk.clone()),
        ParamSpec::new(st.clone()),
    ];
    let (mf, mr, mp) = b.begin_function(interner.intern("hof_smuggle"), &ps, true, sp())?;
    b.set_entry(mf);
    let (_, forged) = b.emit_apply(
        mr,
        ApplyTarget::Indirect,
        &[mp[0], mp[1]],
        &[fn_dup_st],
        sp(),
    )?;
    let (_, dup) = b.emit_apply(
        mr,
        ApplyTarget::Indirect,
        &[forged[0], mp[2]],
        &[st.clone(), st],
        sp(),
    )?;
    b.set_region_results(mr, &[dup[0], dup[1]])?;
    assert_rejected_all_three(&b.finish(), &interner, "f2a_unknown_callee_forged_fn_out")?;

    // 2. F2(b) Mode 3 state forgery: g: Unknown called with fn_st: Function{[State]->[State]}.
    let mut b = ModuleBuilder::new();
    let ps = [ParamSpec::new(unk.clone()), ParamSpec::new(fn_st)];
    let (mf, mr, mp) = b.begin_function(interner.intern("hof_invoke"), &ps, true, sp())?;
    b.set_entry(mf);
    let (_, out) = b.emit_apply(
        mr,
        ApplyTarget::Indirect,
        &[mp[0], mp[1]],
        from_ref(&unk),
        sp(),
    )?;
    b.set_region_results(mr, &[out[0]])?;
    assert_rejected_all_three(&b.finish(), &interner, "f2b_unknown_callee_state_fn_arg")?;

    // 3. Opaque Union([Function{[State]->[State]}, Int]) callee called with Int(42).
    let mut b = ModuleBuilder::new();
    let u_fn = EdgeFact::typed(ZirType::Union(vec![fn_st_ty, ZirType::Int]));
    let (mf, mr, mp) = b.begin_function(
        interner.intern("hof_u"),
        &[ParamSpec::new(u_fn)],
        true,
        sp(),
    )?;
    b.set_entry(mf);
    let (_, k42) = b.emit_const(mr, ConstVal::Int(Int::from(42)), int_f, sp())?;
    let (_, out) = b.emit_apply(mr, ApplyTarget::Indirect, &[mp[0], k42], &[unk], sp())?;
    b.set_region_results(mr, &[out[0]])?;
    assert_rejected_all_three(&b.finish(), &interner, "f2c_union_state_fn_callee")?;
    Ok(())
}

#[test]
fn r8_b1_f3_union_state_fn_sig_and_slot_mismatch_rejected_all_three() -> TestRes {
    let mut interner = Interner::new();
    let p_io = interner.intern("io");
    let st = EdgeFact::typed(ZirType::State(p_io));
    let u_st = EdgeFact::typed(ZirType::Union(vec![ZirType::State(p_io), ZirType::Int]));
    let fn_st = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::State(p_io)],
        results: vec![ZirType::State(p_io)],
    });
    let fn_u_st = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Union(vec![ZirType::State(p_io), ZirType::Int])],
        results: vec![ZirType::State(p_io)],
    });

    // 1. Exact F3 exploit: push_lam: Function{[State]->[State]} passed to hof expecting
    //    Function{[Union([State, Int])]->[State]}, which calls f(u42).
    let mut b = ModuleBuilder::new();
    let (hf, hr, hp) = b.begin_function(
        interner.intern("hof"),
        &[ParamSpec::new(fn_u_st.clone())],
        false,
        sp(),
    )?;
    let u42 = emit_int42_as_mixed_union(&mut b, hr, &u_st)?;
    let (_, ho) = b.emit_apply(
        hr,
        ApplyTarget::Indirect,
        &[hp[0], u42],
        from_ref(&st),
        sp(),
    )?;
    b.set_region_results(hr, &[ho[0]])?;
    let (mf, mr, _) = b.begin_function(interner.intern("main"), &[], true, sp())?;
    b.set_entry(mf);
    let push_lam = emit_push_state_lambda(&mut b, mr, p_io, fn_st.clone())?;
    let (_, mo) = b.emit_apply(
        mr,
        ApplyTarget::Direct(hf),
        &[push_lam],
        from_ref(&st),
        sp(),
    )?;
    b.set_region_results(mr, &[mo[0]])?;
    assert_rejected_all_three(&b.finish(), &interner, "f3_fn_sig_state_vs_union")?;

    // 2. Sibling: lambda annotated Function{[Union([State, Int])]->[State]} with State or Unknown body.
    for unk_body in [false, true] {
        let mut b = ModuleBuilder::new();
        let (uf, ur, up) = b.begin_function(
            interner.intern("use_st"),
            &[ParamSpec::new(st.clone())],
            false,
            sp(),
        )?;
        let (_, k7) = b.emit_const(
            ur,
            ConstVal::Int(Int::from(7)),
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?;
        let (_, pu) =
            b.emit_port_call(ur, p_io, PortOp::Push, &[up[0], k7], from_ref(&st), sp())?;
        b.set_region_results(ur, &[pu[0]])?;
        let (mf, mr, _) = b.begin_function(interner.intern("main"), &[], true, sp())?;
        b.set_entry(mf);
        let lam = if unk_body {
            let (lb, lp) =
                b.create_region(RegionKind::Lambda, &[ParamSpec::new(EdgeFact::unknown())])?;
            let (_, lo) =
                b.emit_apply(lb, ApplyTarget::Direct(uf), &[lp[0]], from_ref(&st), sp())?;
            b.set_region_results(lb, &[lo[0]])?;
            b.emit_lambda(mr, lb, 1, 1, &[], fn_u_st.clone(), sp())?.1
        } else {
            emit_push_state_lambda(&mut b, mr, p_io, fn_u_st.clone())?
        };
        b.set_region_results(mr, &[lam])?;
        assert_rejected_all_three(
            &b.finish(),
            &interner,
            &format!("f3_lam_union_unk={unk_body}"),
        )?;
    }

    // 3. Sibling: hof(f: Function{[State]->[State]}) calling f(u42: Union([State, Int])),
    //    AND direct call use_st(u42: Union([State, Int])).
    let mut b = ModuleBuilder::new();
    let (mf, mr, mp) = b.begin_function(
        interner.intern("hof_slot"),
        &[ParamSpec::new(fn_st)],
        true,
        sp(),
    )?;
    b.set_entry(mf);
    let u42 = emit_int42_as_mixed_union(&mut b, mr, &u_st)?;
    let (_, o) = b.emit_apply(
        mr,
        ApplyTarget::Indirect,
        &[mp[0], u42],
        from_ref(&st),
        sp(),
    )?;
    b.set_region_results(mr, &[o[0]])?;
    assert_rejected_all_three(&b.finish(), &interner, "f3_indirect_union_into_state_slot")?;

    let mut b = ModuleBuilder::new();
    let (uf, ur, up) = b.begin_function(
        interner.intern("use_st"),
        &[ParamSpec::new(st.clone())],
        false,
        sp(),
    )?;
    b.set_region_results(ur, &[up[0]])?;
    let (mf, mr, _) = b.begin_function(interner.intern("main"), &[], true, sp())?;
    b.set_entry(mf);
    let u42 = emit_int42_as_mixed_union(&mut b, mr, &u_st)?;
    let (_, o) = b.emit_apply(mr, ApplyTarget::Direct(uf), &[u42], &[st], sp())?;
    b.set_region_results(mr, &[o[0]])?;
    assert_rejected_all_three(&b.finish(), &interner, "f3_direct_union_into_state_slot")?;
    Ok(())
}
