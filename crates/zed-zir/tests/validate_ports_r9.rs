#![forbid(unsafe_code)]
//! Round-9 `#1077` regressions for `R9-CONV-ZIR` (`R9-U1`..`R9-U6`):
//! - `R9-U1`: universal exact state-type & port-tag equality across `Gamma`, `Theta`,
//!   `ElseHandle`, `LoadParam`, `Apply`, polymorphic `Unknown` hops, cross-SCC wrappers,
//!   and `PortCall` (zero mixed-union bridges, zero cross-port relabeling).
//! - `R9-U2`: non-token origin hardening (`Prim`, `Lambda`, `Const` incl. `Const(Unit): State`,
//!   `PortCall` data outputs, escaping-lambda forged results, and polymorphic callee returns).
//! - `R9-U3` & `R9-U6` (M13): escaping-lambda body `type_has_state`, `Union`-typed escaping
//!   lambdas, and `fn_sig_has_unknown` (non-state `Unknown` & nested `Function` `Unknown`).
//! - `R9-U4`: interprocedural `RootPort` mint accounting (double mint, `Gamma` branch merge,
//!   `Theta` loop mint, escaping-lambda mint, recursive SCC double mint vs base-case mint).
//! - `R9-U6` (M12): `State` argument into opaque callee undeclared slot via polymorphic caller.
//!
//! Every case verifies all three entrypoints (`validate_module`, `decode_text`, `decode_binary`)
//! alongside an accepted positive control.

use std::error::Error;
use std::slice::from_ref;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PortOp, PrimOp, RegionId,
    RegionKind, ValueId, ZirError, ZirModule, ZirType, decode_binary, decode_text, encode_binary,
    encode_text, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

const ORIGIN: &str = "cannot originate from";
const ESC_SIG: &str = "escaping lambda carrying or matching State";
const BAD_IN: &str = "port call input 0";
const BAD_OUT: &str = "port call state output";

fn sp() -> Span {
    Span::synthetic()
}

fn int(b: &mut ModuleBuilder, r: RegionId, k: i64) -> Result<ValueId, ZirError> {
    let fact = EdgeFact::typed(ZirType::Int);
    Ok(b.emit_const(r, ConstVal::Int(Int::from(k)), fact, sp())?.1)
}

fn push(b: &mut ModuleBuilder, r: RegionId, port: SymId, s: ValueId) -> Result<ValueId, ZirError> {
    let st = EdgeFact::typed(ZirType::State(port));
    let k = int(b, r, 7)?;
    Ok(
        b.emit_port_call(r, port, PortOp::Push, &[s, k], from_ref(&st), sp())?
            .1[0],
    )
}

fn assert_rejected_all_three(m: &ZirModule, i: &Interner, needle: &str, label: &str) -> TestRes {
    let v_res = validate_module(m);
    assert!(
        matches!(
            &v_res,
            Err(ZirError::PortStateViolation { reason, .. }) if reason.contains(needle)
        ),
        "{label}: validate_module must reject with `{needle}`, got {v_res:?}"
    );
    let txt = encode_text(m, i)?;
    assert!(
        decode_text(&txt, &mut Interner::new()).is_err(),
        "{label}: decode_text must reject"
    );
    let bin = encode_binary(m, i)?;
    assert!(
        decode_binary(&bin, &mut Interner::new()).is_err(),
        "{label}: decode_binary must reject"
    );
    Ok(())
}

fn assert_accepted_all_three(m: &ZirModule, i: &Interner, label: &str) -> TestRes {
    let v_res = validate_module(m);
    assert!(
        v_res.is_ok(),
        "{label}: control must validate, got {v_res:?}"
    );
    let txt = encode_text(m, i)?;
    decode_text(&txt, &mut Interner::new())?;
    let bin = encode_binary(m, i)?;
    decode_binary(&bin, &mut Interner::new())?;
    Ok(())
}

/// Builds a cast from `src_ty` to `dst_ty` via one of:
/// 0 = Gamma, 1 = LoadParam, 2 = Theta, 3 = ElseHandle, 4 = poly Direct, 5 = poly known Lambda.
fn build_cast_via(
    i: &mut Interner,
    kind: u8,
    src_ty: ZirType,
    dst_ty: ZirType,
) -> Result<ZirModule, ZirError> {
    let src_f = EdgeFact::typed(src_ty);
    let dst_f = EdgeFact::typed(dst_ty);
    let unk = EdgeFact::unknown();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (mf, mr, mp) = b.begin_function(
        i.intern("main"),
        &[ParamSpec::new(src_f.clone())],
        true,
        sp(),
    )?;
    b.set_entry(mf);
    let out = match kind {
        0 => {
            let (_, ct) = b.emit_const(mr, ConstVal::Bool(true), bool_f, sp())?;
            let (gb, gp) =
                b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(dst_f.clone())])?;
            b.set_region_results(gb, &[gp[0]])?;
            b.emit_gamma(mr, ct, &[mp[0]], &[gb], from_ref(&dst_f), sp())?
                .1[0]
        }
        1 => b.emit_load_param(mr, 0, dst_f, sp())?.1,
        2 => {
            let (tb, tp) =
                b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(dst_f.clone())])?;
            let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bool_f, sp())?;
            b.set_region_results(tb, &[cf, tp[0]])?;
            b.emit_theta(mr, tb, &[mp[0]], from_ref(&dst_f), sp())?.1[0]
        }
        3 => {
            let a = i.intern("err");
            let (eb, ep) =
                b.create_region(RegionKind::ElseBody, &[ParamSpec::new(dst_f.clone())])?;
            b.set_region_results(eb, &[ep[0]])?;
            let (eh, ehp) = b.create_region(
                RegionKind::ElseHandler,
                &[
                    ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(a)))),
                    ParamSpec::new(dst_f.clone()),
                ],
            )?;
            b.set_region_results(eh, &[ehp[1]])?;
            let arms = [ElseArm {
                atom: a,
                handler: eh,
            }];
            b.emit_else_handle(mr, eb, &arms, None, &[mp[0]], from_ref(&dst_f), sp())?
                .1[0]
        }
        4 => {
            let (idf, idr, idp) = b.begin_function(
                i.intern("id_unk"),
                &[ParamSpec::new(unk.clone())],
                false,
                sp(),
            )?;
            b.set_region_results(idr, &[idp[0]])?;
            b.emit_apply(
                mr,
                ApplyTarget::Direct(idf),
                &[mp[0]],
                from_ref(&dst_f),
                sp(),
            )?
            .1[0]
        }
        _ => {
            let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])?;
            b.set_region_results(lb, &[lp[0]])?;
            let (_, lam) = b.emit_lambda(mr, lb, 1, 1, &[], unk, sp())?;
            b.emit_apply(
                mr,
                ApplyTarget::Indirect,
                &[lam, mp[0]],
                from_ref(&dst_f),
                sp(),
            )?
            .1[0]
        }
    };
    b.set_region_results(mr, &[out])?;
    Ok(b.finish())
}

#[test]
fn r9_u1_mixed_union_state_casts_across_all_transfer_forms_rejected_all_three() -> TestRes {
    let mut i = Interner::new();
    let io = i.intern("io");
    let st = ZirType::State(io);
    let u_st = ZirType::Union(vec![st.clone(), ZirType::Int]);
    for kind in 0..6u8 {
        assert_accepted_all_three(
            &build_cast_via(&mut i, kind, st.clone(), st.clone())?,
            &i,
            &format!("same_state_kind={kind}"),
        )?;
        for (src, dst, tag) in [
            (ZirType::Int, u_st.clone(), "int_to_union"),
            (u_st.clone(), ZirType::Int, "union_to_int"),
            (u_st.clone(), st.clone(), "union_to_state"),
            (st.clone(), u_st.clone(), "state_to_union"),
        ] {
            let needle =
                if kind == 1 || (kind >= 4 && matches!(tag, "union_to_int" | "state_to_union")) {
                    BAD_OUT
                } else {
                    BAD_IN
                };
            let m = build_cast_via(&mut i, kind, src, dst)?;
            assert_rejected_all_three(&m, &i, needle, &format!("{tag}_kind={kind}"))?;
        }
    }
    Ok(())
}

#[test]
fn r9_u1_cross_port_relabeling_and_cross_scc_wrapper_rejected_all_three() -> TestRes {
    let mut i = Interner::new();
    let io = i.intern("io");
    let net = i.intern("net");
    let st_io = ZirType::State(io);
    let st_net = ZirType::State(net);
    // 1. Direct & polymorphic cross-port casts across all 6 transfer kinds (A5a-A5c).
    for kind in 0..6u8 {
        let needle = if kind == 1 { BAD_OUT } else { BAD_IN };
        let m = build_cast_via(&mut i, kind, st_io.clone(), st_net.clone())?;
        assert_rejected_all_three(&m, &i, needle, &format!("cross_port_kind={kind}"))?;
    }
    // 2. Direct PortCall(net, Push, [s_io: State(io), 7]) -> State(net) (A5d).
    for same in [true, false] {
        let mut b = ModuleBuilder::new();
        let in_f = EdgeFact::typed(if same { st_net.clone() } else { st_io.clone() });
        let (mf, mr, mp) =
            b.begin_function(i.intern("main"), &[ParamSpec::new(in_f)], true, sp())?;
        b.set_entry(mf);
        let o = push(&mut b, mr, net, mp[0])?;
        b.set_region_results(mr, &[o])?;
        if same {
            assert_accepted_all_three(&b.finish(), &i, "portcall_same_port_ctl")?;
        } else {
            assert_rejected_all_three(&b.finish(), &i, "input 0", "portcall_cross_port_a5d")?;
        }
    }
    // 3. 2-hop cross-SCC wrapper: main(s: State(io)) -> wrap(x: Unknown) -> use_net(q: State(net)).
    for same in [true, false] {
        let mut b = ModuleBuilder::new();
        let unk = EdgeFact::unknown();
        let net_f = EdgeFact::typed(st_net.clone());
        let (uf, ur, up) = b.begin_function(
            i.intern("use_net"),
            &[ParamSpec::new(net_f.clone())],
            false,
            sp(),
        )?;
        let uo = push(&mut b, ur, net, up[0])?;
        b.set_region_results(ur, &[uo])?;
        let (wf, wr, wp) = b.begin_function(
            i.intern("wrap"),
            &[ParamSpec::new(unk.clone())],
            false,
            sp(),
        )?;
        let (_, wo) = b.emit_apply(wr, ApplyTarget::Direct(uf), &[wp[0]], from_ref(&unk), sp())?;
        b.set_region_results(wr, &[wo[0]])?;
        let arg_f = EdgeFact::typed(if same { st_net.clone() } else { st_io.clone() });
        let (mf, mr, mp) =
            b.begin_function(i.intern("main"), &[ParamSpec::new(arg_f)], true, sp())?;
        b.set_entry(mf);
        let (_, mo) = b.emit_apply(
            mr,
            ApplyTarget::Direct(wf),
            &[mp[0]],
            from_ref(&net_f),
            sp(),
        )?;
        b.set_region_results(mr, &[mo[0]])?;
        if same {
            assert_accepted_all_three(&b.finish(), &i, "cross_scc_same_port_ctl")?;
        } else {
            assert_rejected_all_three(&b.finish(), &i, BAD_IN, "cross_scc_cross_port")?;
        }
    }
    Ok(())
}

/// `main(s: State(io))` pushes on a value typed `State(io)` from:
/// 0 = param `s` (control), 1 = `Prim(Add)`, 2 = `Const(Int 3)`, 3 = `Const(Unit): State(io)`.
fn build_typed_state_origin(i: &mut Interner, src: u8) -> Result<ZirModule, ZirError> {
    let io = i.intern("io");
    let st = EdgeFact::typed(ZirType::State(io));
    let mut b = ModuleBuilder::new();
    let (mf, mr, mp) =
        b.begin_function(i.intern("main"), &[ParamSpec::new(st.clone())], true, sp())?;
    b.set_entry(mf);
    let x = match src {
        0 => mp[0],
        1 => {
            let k = int(&mut b, mr, 1)?;
            b.emit_prim(mr, PrimOp::Add, &[k, k], st, sp())?.1
        }
        2 => b.emit_const(mr, ConstVal::Int(Int::from(3)), st, sp())?.1,
        _ => b.emit_const(mr, ConstVal::Unit, st, sp())?.1,
    };
    let o = push(&mut b, mr, io, x)?;
    let results = if src == 0 { vec![o] } else { vec![o, mp[0]] };
    b.set_region_results(mr, &results)?;
    Ok(b.finish())
}

fn build_read_data_output(i: &mut Interner, forged: bool) -> Result<ZirModule, ZirError> {
    let io = i.intern("io");
    let net = i.intern("net");
    let st = EdgeFact::typed(ZirType::State(io));
    let st_net = EdgeFact::typed(ZirType::State(net));
    let data = if forged {
        st_net.clone()
    } else {
        EdgeFact::typed(ZirType::Int)
    };
    let mut b = ModuleBuilder::new();
    let (mf, mr, mp) = b.begin_function(
        i.intern("main"),
        &[ParamSpec::new(st.clone()), ParamSpec::new(st_net)],
        true,
        sp(),
    )?;
    b.set_entry(mf);
    let (_, ro) = b.emit_port_call(mr, io, PortOp::Read, &[mp[0]], &[data, st], sp())?;
    b.set_region_results(mr, &[ro[0], ro[1], mp[1]])?;
    Ok(b.finish())
}

#[test]
fn r9_u2_state_token_origin_prim_const_unit_and_read_data_rejected_all_three() -> TestRes {
    let mut i = Interner::new();
    assert_accepted_all_three(&build_typed_state_origin(&mut i, 0)?, &i, "param control")?;
    for (src, label) in [
        (1, "Prim typed State"),
        (2, "Const(Int) typed State"),
        (3, "Const(Unit) typed State"),
    ] {
        let m = build_typed_state_origin(&mut i, src)?;
        assert_rejected_all_three(&m, &i, ORIGIN, label)?;
    }
    assert_accepted_all_three(&build_read_data_output(&mut i, false)?, &i, "Read control")?;
    assert_rejected_all_three(
        &build_read_data_output(&mut i, true)?,
        &i,
        ORIGIN,
        "Read data output typed State",
    )
}

/// Escaping lambda forged second result (`forge`: 0=ctl, 1=Prim, 2=Const) AND polymorphic callee
/// `mk() -> Unknown` returning `Prim`/`Const` called expecting `State(io)` (Solution A).
#[test]
fn r9_u2_escaping_lambda_forged_result_and_poly_callee_non_token_rejected_all_three() -> TestRes {
    let mut i = Interner::new();
    let io = i.intern("io");
    let st_ty = ZirType::State(io);
    let st = EdgeFact::typed(st_ty.clone());
    let unk = EdgeFact::unknown();
    for forge in 0..3u8 {
        let n_res = if forge == 0 { 1 } else { 2 };
        let out_facts = vec![st.clone(); n_res];
        let fn_f = EdgeFact::typed(ZirType::Function {
            params: vec![st_ty.clone()],
            results: vec![st_ty.clone(); n_res],
        });
        let mut b = ModuleBuilder::new();
        let (hf, hr, hp) = b.begin_function(
            i.intern("hof"),
            &[ParamSpec::new(fn_f.clone()), ParamSpec::new(st.clone())],
            false,
            sp(),
        )?;
        let (_, ho) = b.emit_apply(hr, ApplyTarget::Indirect, &[hp[0], hp[1]], &out_facts, sp())?;
        b.set_region_results(hr, &ho)?;
        let (mf, mr, mp) =
            b.begin_function(i.intern("main"), &[ParamSpec::new(st.clone())], true, sp())?;
        b.set_entry(mf);
        let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(st.clone())])?;
        let mut lam_results = vec![lp[0]];
        if forge == 1 {
            let k = int(&mut b, lb, 1)?;
            lam_results.push(b.emit_prim(lb, PrimOp::Add, &[k, k], unk.clone(), sp())?.1);
        } else if forge == 2 {
            let c = ConstVal::Int(Int::from(3));
            lam_results.push(b.emit_const(lb, c, unk.clone(), sp())?.1);
        }
        b.set_region_results(lb, &lam_results)?;
        let arity = u32::try_from(n_res).unwrap_or(u32::MAX);
        let (_, lam) = b.emit_lambda(mr, lb, 1, arity, &[], fn_f, sp())?;
        let (_, outs) =
            b.emit_apply(mr, ApplyTarget::Direct(hf), &[lam, mp[0]], &out_facts, sp())?;
        let mut pushed = Vec::with_capacity(n_res);
        for &o in &outs {
            pushed.push(push(&mut b, mr, io, o)?);
        }
        b.set_region_results(mr, &pushed)?;
        if forge == 0 {
            assert_accepted_all_three(&b.finish(), &i, "hof_identity_ctl")?;
        } else {
            assert_rejected_all_three(&b.finish(), &i, ORIGIN, &format!("hof_forge={forge}"))?;
        }
    }

    // Polymorphic callee `mk() -> Unknown` returning Prim(Add) or Const(Int 3) called as State(io).
    for (use_prim, expect_state) in [(true, false), (true, true), (false, true)] {
        let mut b = ModuleBuilder::new();
        let (mkf, mkr, _) = b.begin_function(i.intern("mk"), &[], false, sp())?;
        let v = if use_prim {
            let k = int(&mut b, mkr, 1)?;
            b.emit_prim(mkr, PrimOp::Add, &[k, k], unk.clone(), sp())?.1
        } else {
            b.emit_const(mkr, ConstVal::Int(Int::from(3)), unk.clone(), sp())?
                .1
        };
        b.set_region_results(mkr, &[v])?;
        let (mf, mr, _) = b.begin_function(i.intern("main"), &[], true, sp())?;
        b.set_entry(mf);
        let out_f = if expect_state {
            st.clone()
        } else {
            EdgeFact::typed(ZirType::Int)
        };
        let (_, o) = b.emit_apply(mr, ApplyTarget::Direct(mkf), &[], from_ref(&out_f), sp())?;
        let res = if expect_state {
            push(&mut b, mr, io, o[0])?
        } else {
            o[0]
        };
        b.set_region_results(mr, &[res])?;
        if expect_state {
            assert_rejected_all_three(
                &b.finish(),
                &i,
                BAD_OUT,
                &format!("poly_mk_prim={use_prim}"),
            )?;
        } else {
            assert_accepted_all_three(&b.finish(), &i, "poly_mk_int_ctl")?;
        }
    }
    Ok(())
}

#[test]
fn r9_u3_escaping_lambda_body_fn_param_union_and_m13_unknown_sig_rejected_all_three() -> TestRes {
    let mut i = Interner::new();
    let io = i.intern("io");
    let st_ty = ZirType::State(io);
    let st = EdgeFact::typed(st_ty.clone());
    let unk = EdgeFact::unknown();
    let int_f = EdgeFact::typed(ZirType::Int);

    // 1. R9-C2: Unknown-typed escaping lambda hiding `Function{[] -> [State(io)]}` body param.
    for state_fn_param in [false, true] {
        let mut b = ModuleBuilder::new();
        let (hf, hr, hp) = b.begin_function(
            i.intern("hof"),
            &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
            false,
            sp(),
        )?;
        let (_, ho) = b.emit_apply(
            hr,
            ApplyTarget::Indirect,
            &[hp[0], hp[1]],
            from_ref(&unk),
            sp(),
        )?;
        b.set_region_results(hr, &ho)?;
        let (mf, mr, _) = b.begin_function(i.intern("main"), &[], true, sp())?;
        b.set_entry(mf);
        let (gb, _) = b.create_region(RegionKind::Lambda, &[])?;
        let five = int(&mut b, gb, 5)?;
        b.set_region_results(gb, &[five])?;
        let g_fact = EdgeFact::typed(ZirType::Function {
            params: vec![],
            results: vec![ZirType::Int],
        });
        let (_, g_lam) = b.emit_lambda(mr, gb, 0, 1, &[], g_fact, sp())?;
        let (g_param, t_fact) = if state_fn_param {
            (
                EdgeFact::typed(ZirType::Function {
                    params: vec![],
                    results: vec![st_ty.clone()],
                }),
                st.clone(),
            )
        } else {
            (unk.clone(), unk.clone())
        };
        let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(g_param)])?;
        let (_, t) = b.emit_apply(lb, ApplyTarget::Indirect, &[lp[0]], from_ref(&t_fact), sp())?;
        if state_fn_param {
            push(&mut b, lb, io, t[0])?;
        }
        let zero = int(&mut b, lb, 0)?;
        b.set_region_results(lb, &[zero])?;
        let (_, l_lam) = b.emit_lambda(mr, lb, 1, 1, &[], unk.clone(), sp())?;
        let (_, r) = b.emit_apply(
            mr,
            ApplyTarget::Direct(hf),
            &[l_lam, g_lam],
            from_ref(&unk),
            sp(),
        )?;
        b.set_region_results(mr, &r)?;
        if state_fn_param {
            assert_rejected_all_three(&b.finish(), &i, ESC_SIG, "r9_c2_body_state_fn_param")?;
        } else {
            assert_accepted_all_three(&b.finish(), &i, "r9_c2_ctl")?;
        }
    }

    // 2. C1: Escaping dup lambda typed Union([Function{[State]->[State,State]}, Int]).
    {
        let mut b = ModuleBuilder::new();
        let (mf, mr, _) = b.begin_function(i.intern("main"), &[], true, sp())?;
        b.set_entry(mf);
        let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])?;
        b.set_region_results(lb, &[lp[0], lp[0]])?;
        let u_fn = EdgeFact::typed(ZirType::Union(vec![
            ZirType::Function {
                params: vec![st_ty.clone()],
                results: vec![st_ty.clone(), st_ty.clone()],
            },
            ZirType::Int,
        ]));
        let (_, lam) = b.emit_lambda(mr, lb, 1, 2, &[], u_fn, sp())?;
        b.set_region_results(mr, &[lam])?;
        assert_rejected_all_three(&b.finish(), &i, ESC_SIG, "c1_union_typed_escaping_lambda")?;
    }

    // 3. M13 + C3: kills removing `fn_sig_has_unknown` from `check_escaping_lambda_state`:
    //    (a) `|p: State(io), x: Int| -> (push(p, 7), x)` annotated `Function{[State, Unknown]->[State, Int]}`
    //    (b) nested `Function{[Function{[Unknown]->[State]}]->[Int]}` (C3)
    //    + concrete positive control `Function{[State, Int]->[State, Int]}`.
    for (non_state_unk, label) in [(false, "m13_concrete_ctl"), (true, "m13_non_state_unknown")] {
        let mut b = ModuleBuilder::new();
        let (mf, mr, _) = b.begin_function(i.intern("main"), &[], true, sp())?;
        b.set_entry(mf);
        let (lb, lp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(st.clone()), ParamSpec::new(int_f.clone())],
        )?;
        let po = push(&mut b, lb, io, lp[0])?;
        b.set_region_results(lb, &[po, lp[1]])?;
        let lam_f = EdgeFact::typed(ZirType::Function {
            params: vec![
                st_ty.clone(),
                if non_state_unk {
                    ZirType::Unknown
                } else {
                    ZirType::Int
                },
            ],
            results: vec![st_ty.clone(), ZirType::Int],
        });
        let (_, lam) = b.emit_lambda(mr, lb, 2, 2, &[], lam_f, sp())?;
        b.set_region_results(mr, &[lam])?;
        if non_state_unk {
            assert_rejected_all_three(&b.finish(), &i, ESC_SIG, label)?;
        } else {
            assert_accepted_all_three(&b.finish(), &i, label)?;
        }
    }
    {
        let mut b = ModuleBuilder::new();
        let (mf, mr, _) = b.begin_function(i.intern("main"), &[], true, sp())?;
        b.set_entry(mf);
        let nested_fn = ZirType::Function {
            params: vec![ZirType::Unknown],
            results: vec![st_ty],
        };
        let (lb, _) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(EdgeFact::typed(nested_fn.clone()))],
        )?;
        let z = int(&mut b, lb, 0)?;
        b.set_region_results(lb, &[z])?;
        let outer_f = EdgeFact::typed(ZirType::Function {
            params: vec![nested_fn],
            results: vec![ZirType::Int],
        });
        let (_, lam) = b.emit_lambda(mr, lb, 1, 1, &[], outer_f, sp())?;
        b.set_region_results(mr, &[lam])?;
        assert_rejected_all_three(&b.finish(), &i, ESC_SIG, "c3_nested_fn_unknown_sig")?;
    }
    Ok(())
}

#[test]
fn r9_u4_interprocedural_root_port_mint_accounting_all_three() -> TestRes {
    let mut i = Interner::new();
    let io = i.intern("io");
    let st = EdgeFact::typed(ZirType::State(io));
    let unit_f = EdgeFact::typed(ZirType::Unit);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let emit_mint_fn = |b: &mut ModuleBuilder, name: SymId| -> Result<zed_zir::FuncId, ZirError> {
        let (fid, rid, _) = b.begin_function(name, &[], false, sp())?;
        let (_, u) = b.emit_const(rid, ConstVal::Unit, unit_f.clone(), sp())?;
        let o = push(b, rid, io, u)?;
        b.set_region_results(rid, &[o])?;
        Ok(fid)
    };

    // 1. Sequential double-mint `(mint(), mint())` -> MSG_ROOT_DUP; single `mint()` -> OK.
    for twice in [false, true] {
        let mut b = ModuleBuilder::new();
        let mint = emit_mint_fn(&mut b, i.intern("mint"))?;
        let (mf, mr, _) = b.begin_function(i.intern("main"), &[], true, sp())?;
        b.set_entry(mf);
        let (_, s1) = b.emit_apply(mr, ApplyTarget::Direct(mint), &[], from_ref(&st), sp())?;
        if twice {
            let (_, s2) = b.emit_apply(mr, ApplyTarget::Direct(mint), &[], from_ref(&st), sp())?;
            b.set_region_results(mr, &[s1[0], s2[0]])?;
            assert_rejected_all_three(&b.finish(), &i, "minted more than once", "double_mint")?;
        } else {
            b.set_region_results(mr, &[s1[0]])?;
            assert_accepted_all_three(&b.finish(), &i, "single_mint_ctl")?;
        }
    }

    // 2. Mutually exclusive `Gamma` branches each calling `mint()` -> OK!
    {
        let mut b = ModuleBuilder::new();
        let mint = emit_mint_fn(&mut b, i.intern("mint"))?;
        let (mf, mr, mp) = b.begin_function(
            i.intern("main"),
            &[ParamSpec::new(bool_f.clone())],
            true,
            sp(),
        )?;
        b.set_entry(mf);
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, o0) = b.emit_apply(b0, ApplyTarget::Direct(mint), &[], from_ref(&st), sp())?;
        b.set_region_results(b0, &[o0[0]])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, o1) = b.emit_apply(b1, ApplyTarget::Direct(mint), &[], from_ref(&st), sp())?;
        b.set_region_results(b1, &[o1[0]])?;
        let (_, g) = b.emit_gamma(mr, mp[0], &[], &[b0, b1], from_ref(&st), sp())?;
        b.set_region_results(mr, &[g[0]])?;
        assert_accepted_all_three(&b.finish(), &i, "gamma_mutually_exclusive_mint")?;
    }

    // 3. Calling `mint()` inside `ThetaBody` -> rejected (`MSG_THETA_OUTER`).
    {
        let mut b = ModuleBuilder::new();
        let mint = emit_mint_fn(&mut b, i.intern("mint"))?;
        let (mf, mr, _) = b.begin_function(i.intern("main"), &[], true, sp())?;
        b.set_entry(mf);
        let (_, u) = b.emit_const(mr, ConstVal::Unit, unit_f.clone(), sp())?;
        let (tb, _) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(EdgeFact::unknown())],
        )?;
        let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp())?;
        let (_, mo) = b.emit_apply(tb, ApplyTarget::Direct(mint), &[], from_ref(&st), sp())?;
        b.set_region_results(tb, &[cf, mo[0]])?;
        let (_, th) = b.emit_theta(mr, tb, &[u], from_ref(&st), sp())?;
        b.set_region_results(mr, &[th[0]])?;
        assert_rejected_all_three(&b.finish(), &i, "loop body", "theta_mint_rejected")?;
    }

    // 4. Calling `mint()` inside an escaping `Lambda` -> rejected (`MSG_LAM_OUTER`).
    {
        let mut b = ModuleBuilder::new();
        let mint = emit_mint_fn(&mut b, i.intern("mint"))?;
        let (mf, mr, _) = b.begin_function(i.intern("main"), &[], true, sp())?;
        b.set_entry(mf);
        let (lb, _) = b.create_region(RegionKind::Lambda, &[])?;
        let (_, mo) = b.emit_apply(lb, ApplyTarget::Direct(mint), &[], from_ref(&st), sp())?;
        b.set_region_results(lb, &[mo[0]])?;
        let fn_f = EdgeFact::typed(ZirType::Function {
            params: vec![],
            results: vec![ZirType::State(io)],
        });
        let (_, lam) = b.emit_lambda(mr, lb, 0, 1, &[], fn_f, sp())?;
        b.set_region_results(mr, &[lam])?;
        assert_rejected_all_three(&b.finish(), &i, "lambda body", "escaping_lam_mint_rejected")?;
    }

    // 5. Same-SCC self-recursive minting: base-case-only branch OK; unconditional mint+rec REJECTED.
    for same_path in [false, true] {
        let mut b = ModuleBuilder::new();
        let (rf, rr, rp) = b.begin_function(
            i.intern("rec_mint"),
            &[ParamSpec::new(bool_f.clone())],
            true,
            sp(),
        )?;
        b.set_entry(rf);
        if same_path {
            let (_, u) = b.emit_const(rr, ConstVal::Unit, unit_f.clone(), sp())?;
            let s1 = push(&mut b, rr, io, u)?;
            let (_, s2) = b.emit_apply(
                rr,
                ApplyTarget::Direct(rf),
                &[rp[0]],
                &[st.clone(), st.clone()],
                sp(),
            )?;
            b.set_region_results(rr, &[s1, s2[0]])?;
            assert_rejected_all_three(&b.finish(), &i, "minted more than once", "rec_double_mint")?;
        } else {
            let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, u) = b.emit_const(b0, ConstVal::Unit, unit_f.clone(), sp())?;
            let o0 = push(&mut b, b0, io, u)?;
            b.set_region_results(b0, &[o0])?;
            let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, o1) =
                b.emit_apply(b1, ApplyTarget::Direct(rf), &[rp[0]], from_ref(&st), sp())?;
            b.set_region_results(b1, &[o1[0]])?;
            let (_, g) = b.emit_gamma(rr, rp[0], &[], &[b0, b1], from_ref(&st), sp())?;
            b.set_region_results(rr, &[g[0]])?;
            assert_accepted_all_three(&b.finish(), &i, "rec_base_case_mint_ctl")?;
        }
    }
    Ok(())
}

/// `hof(f: Unknown, x: Unknown) = f(x)` called from `main(f: Unknown, a: arg_ty)`.
/// Kills M12 (`mark_concrete_non_state(arg)` at opaque `Apply` undeclared slot).
#[test]
fn r9_state_into_opaque_callee_undeclared_slot_via_poly_caller_rejected_all_three() -> TestRes {
    let mut i = Interner::new();
    let io = i.intern("io");
    let unk = EdgeFact::unknown();
    for (arg_ty, accept) in [(ZirType::Int, true), (ZirType::State(io), false)] {
        let mut b = ModuleBuilder::new();
        let (hf, hr, hp) = b.begin_function(
            i.intern("hof"),
            &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
            false,
            sp(),
        )?;
        let (_, ho) = b.emit_apply(
            hr,
            ApplyTarget::Indirect,
            &[hp[0], hp[1]],
            from_ref(&unk),
            sp(),
        )?;
        b.set_region_results(hr, &ho)?;
        let (mf, mr, mp) = b.begin_function(
            i.intern("main"),
            &[
                ParamSpec::new(unk.clone()),
                ParamSpec::new(EdgeFact::typed(arg_ty)),
            ],
            true,
            sp(),
        )?;
        b.set_entry(mf);
        let (_, r) = b.emit_apply(
            mr,
            ApplyTarget::Direct(hf),
            &[mp[0], mp[1]],
            from_ref(&unk),
            sp(),
        )?;
        b.set_region_results(mr, &r)?;
        if accept {
            assert_accepted_all_three(&b.finish(), &i, "m12_int_ctl")?;
        } else {
            assert_rejected_all_three(&b.finish(), &i, BAD_IN, "m12_state_opaque_undeclared")?;
        }
    }
    Ok(())
}
