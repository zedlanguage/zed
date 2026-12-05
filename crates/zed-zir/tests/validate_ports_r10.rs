#![forbid(unsafe_code)]
//! Round-10 `#1077` regressions for `R10-CONV-ZIR` (`R10-U1`, `R10-U2`, `R10-U3`, `R10-U6`):
//! - `R10-U3` (`R10-C1`/`R10-C2`): called-callable one-port root-mint rule, SCC member union,
//!   and SCC port deduplication.
//! - `R10-U1`: `ElseHandler` exception-atom parameter (`params[0]`) non-token origin hardening
//!   (`P1`, `P1b`, `P2`, `P3`, `P3b` + accepted controls).
//! - `R10-U2`: `Apply::Indirect` callee slot `ins[0]` `State`/`Unknown` hardening (`P4`, `P5`,
//!   `P5b` + accepted controls).
//! - `R10-U6`: `P10` container-wrapped `Unknown` in escaping-lambda signatures (`Array`, `Set`,
//!   `Range`, `Map`, `Tuple`, `Union`, `Record`) and `R10-C4` survivor witnesses (`V1`/`V2`/`V15`,
//!   `V16`, `V7`, `V14`).
//!
//! Every case verifies all three entry points (`validate_module`, `decode_text`, `decode_binary`).

mod r10_mint;

use std::error::Error;
use std::slice::from_ref;

use r10_mint::{Built, build_gamma_fanout, build_mint_chain, build_mint_ring, int, mint, sp};
use zed_intern::{Interner, SymId};
use zed_zir::validate::{ConsumeViolationKind, MustConsumeSpec, validate_must_consume};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, ParamSpec, PortOp, RegionId,
    RegionKind, ValueId, ZirError, ZirType, decode_binary, decode_text, encode_binary, encode_text,
    validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

const MULTI: &str = "mints root port state tokens for more than one port";
const ROOT_DUP: &str = "minted more than once on an executable path";
const LAM_OUTER: &str = "lambda body cannot consume or return captured outer";
const ORIGIN: &str = "cannot originate from";
const OPAQUE: &str = "opaque indirect call requires explicit Function type";
const ESC_SIG: &str = "escaping lambda carrying or matching State";
const BAD_IN: &str = "port call input 0";
const BAD_OUT: &str = "port call state output";

fn push(b: &mut ModuleBuilder, r: RegionId, port: SymId, s: ValueId) -> Result<ValueId, ZirError> {
    let st = EdgeFact::typed(ZirType::State(port));
    let k = int(b, r, 7)?;
    Ok(
        b.emit_port_call(r, port, PortOp::Push, &[s, k], from_ref(&st), sp())?
            .1[0],
    )
}

fn assert_rejected_all_three(built: Built, needle: &str, label: &str) -> TestRes {
    let (m, i) = built?;
    let v_res = validate_module(&m);
    assert!(
        matches!(
            &v_res,
            Err(ZirError::PortStateViolation { reason, .. }) if reason.contains(needle)
        ),
        "{label}: validate_module must reject with `{needle}`, got {v_res:?}"
    );
    let txt = encode_text(&m, &i)?;
    assert!(
        decode_text(&txt, &mut Interner::new()).is_err(),
        "{label}: decode_text must reject"
    );
    let bin = encode_binary(&m, &i)?;
    assert!(
        decode_binary(&bin, &mut Interner::new()).is_err(),
        "{label}: decode_binary must reject"
    );
    Ok(())
}

fn assert_accepted_all_three(built: Built, label: &str) -> TestRes {
    let (m, i) = built?;
    let v_res = validate_module(&m);
    assert!(
        v_res.is_ok(),
        "{label}: control must validate, got {v_res:?}"
    );
    let txt = encode_text(&m, &i)?;
    decode_text(&txt, &mut Interner::new())?;
    let bin = encode_binary(&m, &i)?;
    decode_binary(&bin, &mut Interner::new())?;
    Ok(())
}

fn build_entry_direct_mints(ports: usize) -> Built {
    let mut i = Interner::new();
    let mut b = ModuleBuilder::new();
    let (mf, mr, _) = b.begin_function(i.intern("main"), &[], true, sp())?;
    b.set_entry(mf);
    for k in 0..ports {
        let pk = i.intern(&format!("p_{k}"));
        mint(&mut b, mr, pk)?;
    }
    let z = int(&mut b, mr, 0)?;
    b.set_region_results(mr, &[z])?;
    Ok((b.finish(), i))
}

fn build_entry_calls_helpers(n: usize, clash: bool) -> Built {
    let mut i = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let mut fids = Vec::with_capacity(n);
    for k in 0..n {
        let (fid, fr, _) = b.begin_function(i.intern(&format!("mint_{k}")), &[], false, sp())?;
        let port_k = if clash && k + 1 == n { 0 } else { k };
        let pk = i.intern(&format!("p_{port_k}"));
        mint(&mut b, fr, pk)?;
        let z = int(&mut b, fr, 0)?;
        b.set_region_results(fr, &[z])?;
        fids.push(fid);
    }
    let (mf, mr, _) = b.begin_function(i.intern("main"), &[], true, sp())?;
    b.set_entry(mf);
    let mut last = int(&mut b, mr, 0)?;
    for fid in fids {
        let (_, o) = b.emit_apply(mr, ApplyTarget::Direct(fid), &[], from_ref(&int_f), sp())?;
        last = o[0];
    }
    b.set_region_results(mr, &[last])?;
    Ok((b.finish(), i))
}

#[test]
fn r10_c1_called_callable_mints_at_most_one_port_all_three() -> TestRes {
    assert_accepted_all_three(build_gamma_fanout(3, 1), "fan-out, 1 port")?;
    assert_rejected_all_three(build_gamma_fanout(3, 2), MULTI, "fan-out, 2 ports")?;
    assert_rejected_all_three(build_gamma_fanout(40, 200), MULTI, "fan-out, 200 ports")?;
    assert_accepted_all_three(build_mint_chain(2, 0), "chain, callee mints 1")?;
    assert_rejected_all_three(build_mint_chain(3, 0), MULTI, "chain, callee mints 2")?;
    assert_accepted_all_three(build_mint_chain(300, 299), "long chain, last one mints")?;
    assert_rejected_all_three(build_mint_chain(300, 298), MULTI, "long chain, last two")?;
    assert_accepted_all_three(build_mint_ring(1, 1, false), "self-recursive, 1 port")?;
    assert_accepted_all_three(build_mint_ring(200, 1, false), "ring of 200, 1 port")?;
    assert_rejected_all_three(build_mint_ring(2, 2, false), MULTI, "ring, 2 ports")?;
    assert_rejected_all_three(build_mint_ring(200, 200, false), MULTI, "ring, 200 ports")?;
    assert_accepted_all_three(build_entry_direct_mints(200), "entry mints 200 ports")?;
    assert_accepted_all_three(build_entry_calls_helpers(200, false), "200 one-port fns")?;
    assert_rejected_all_three(
        build_entry_calls_helpers(200, true),
        ROOT_DUP,
        "two functions minting the same port on one path",
    )
}

fn build_lambda_calls_minting_parent(lam_first: bool, call_it: bool) -> Built {
    let mut i = Interner::new();
    let io = i.intern("io");
    let int_f = EdgeFact::typed(ZirType::Int);
    let lam_f = EdgeFact::typed(ZirType::Function {
        params: Vec::new(),
        results: vec![ZirType::Int],
    });
    let mut b = ModuleBuilder::new();
    let (ff, fr, _) = b.begin_function(i.intern("f"), &[], false, sp())?;
    if !lam_first {
        mint(&mut b, fr, io)?;
    }
    let (lb, _) = b.create_region(RegionKind::Lambda, &[])?;
    b.emit_apply(lb, ApplyTarget::Direct(ff), &[], from_ref(&lam_f), sp())?;
    let z = int(&mut b, lb, 0)?;
    b.set_region_results(lb, &[z])?;
    let (_, lam) = b.emit_lambda(fr, lb, 0, 1, &[], lam_f.clone(), sp())?;
    if lam_first {
        mint(&mut b, fr, io)?;
    }
    b.set_region_results(fr, &[lam])?;
    let (mf, mr, _) = b.begin_function(i.intern("main"), &[], true, sp())?;
    b.set_entry(mf);
    let (_, g) = b.emit_apply(mr, ApplyTarget::Direct(ff), &[], from_ref(&lam_f), sp())?;
    if call_it {
        let (_, r) = b.emit_apply(mr, ApplyTarget::Indirect, &[g[0]], from_ref(&int_f), sp())?;
        b.set_region_results(mr, &[r[0]])?;
    } else {
        b.set_region_results(mr, &[g[0]])?;
    }
    Ok((b.finish(), i))
}

fn build_scc_lambda_calls_minter(order: u8) -> Built {
    let mut i = Interner::new();
    let io = i.intern("io");
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let lam_f = EdgeFact::typed(ZirType::Function {
        params: Vec::new(),
        results: vec![ZirType::Int],
    });
    let mut b = ModuleBuilder::new();
    let names: [&str; 3] = match order {
        0 => ["f", "h", "main"],
        1 => ["h", "f", "main"],
        2 => ["main", "f", "h"],
        _ => ["main", "h", "f"],
    };
    let mut ids = [(FuncId(0), RegionId(0)); 3];
    let mut f_params = Vec::new();
    for name in names {
        let params: &[ParamSpec] = if name == "f" {
            &[ParamSpec::new(bool_f.clone())]
        } else {
            &[]
        };
        let (fid, rid, ps) = b.begin_function(i.intern(name), params, name == "main", sp())?;
        if name == "f" {
            f_params = ps;
        }
        ids[usize::from(name == "h") + 2 * usize::from(name == "main")] = (fid, rid);
    }
    let [(ff, fr), (hf, hr), (mf, mr)] = ids;
    b.set_entry(mf);
    let fp = f_params[0];
    let (lb, _) = b.create_region(RegionKind::Lambda, &[])?;
    let (_, ct) = b.emit_const(lb, ConstVal::Bool(true), bool_f.clone(), sp())?;
    b.emit_apply(lb, ApplyTarget::Direct(ff), &[ct], from_ref(&int_f), sp())?;
    let z = int(&mut b, lb, 0)?;
    b.set_region_results(lb, &[z])?;
    let (_, lam) = b.emit_lambda(hr, lb, 0, 1, &[], lam_f.clone(), sp())?;
    b.set_region_results(hr, &[lam])?;
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    mint(&mut b, b0, io)?;
    let k0 = int(&mut b, b0, 0)?;
    b.set_region_results(b0, &[k0])?;
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.emit_apply(b1, ApplyTarget::Direct(hf), &[], from_ref(&lam_f), sp())?;
    let k1 = int(&mut b, b1, 1)?;
    b.set_region_results(b1, &[k1])?;
    let (_, g) = b.emit_gamma(fr, fp, &[], &[b0, b1], from_ref(&int_f), sp())?;
    b.set_region_results(fr, &[g[0]])?;
    let (_, gl) = b.emit_apply(mr, ApplyTarget::Direct(hf), &[], from_ref(&lam_f), sp())?;
    let mut last = int(&mut b, mr, 0)?;
    for _ in 0..2 {
        let (_, r) = b.emit_apply(mr, ApplyTarget::Indirect, &[gl[0]], from_ref(&int_f), sp())?;
        last = r[0];
    }
    b.set_region_results(mr, &[last])?;
    Ok((b.finish(), i))
}

#[test]
fn r10_c2a_scc_minted_ports_are_the_union_over_every_member_all_three() -> TestRes {
    for lam_first in [false, true] {
        for call_it in [false, true] {
            assert_rejected_all_three(
                build_lambda_calls_minting_parent(lam_first, call_it),
                LAM_OUTER,
                &format!("lambda calls minting parent (lam_first={lam_first}, call={call_it})"),
            )?;
        }
    }
    for order in 0..4u8 {
        assert_rejected_all_three(
            build_scc_lambda_calls_minter(order),
            LAM_OUTER,
            &format!("lambda in SCC calls minter (order={order})"),
        )?;
    }
    Ok(())
}

#[test]
fn r10_c2b_same_port_on_exclusive_paths_of_two_scc_members_all_three() -> TestRes {
    assert_accepted_all_three(build_mint_ring(2, 1, false), "same-port ring control")?;
    assert_accepted_all_three(build_mint_ring(7, 1, false), "7-ring, same port control")?;
    assert_rejected_all_three(
        build_mint_ring(2, 1, true),
        ROOT_DUP,
        "ring then extra mint",
    )
}

/// Builds `R10-U1` `ElseHandler.params[0]` origin probes:
/// 0 = control (`Atom`), 1 = `P1` (`ElseArm` `State`), 2 = `P1b` (`default_arm` `State`),
/// 3 = `P2` (`Function{[]->[State]}`), 4 = `P3` (`Unknown -> id_unk -> State`).
fn build_else_p0_probe(mode: u8) -> Built {
    let mut i = Interner::new();
    let io = i.intern("io");
    let err_a = i.intern("err");
    let st_f = EdgeFact::typed(ZirType::State(io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let unk_f = EdgeFact::unknown();
    let fn_st_f = EdgeFact::typed(ZirType::Function {
        params: Vec::new(),
        results: vec![ZirType::State(io)],
    });
    let mut b = ModuleBuilder::new();
    let id_fid = if mode == 4 {
        let (f, r, p) = b.begin_function(
            i.intern("id_unk"),
            &[ParamSpec::new(unk_f.clone())],
            false,
            sp(),
        )?;
        b.set_region_results(r, &[p[0]])?;
        Some(f)
    } else {
        None
    };
    let (mf, mr, _) = b.begin_function(i.intern("main"), &[], true, sp())?;
    b.set_entry(mf);
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let z = int(&mut b, eb, 0)?;
    b.set_region_results(eb, &[z])?;
    let p0_fact = match mode {
        0 => EdgeFact::typed(ZirType::Atom(Some(err_a))),
        1 | 2 => st_f.clone(),
        3 => fn_st_f,
        _ => unk_f,
    };
    let (eh, ehp) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(p0_fact)])?;
    match mode {
        1 | 2 => {
            push(&mut b, eh, io, ehp[0])?;
        }
        3 => {
            let (_, s1) =
                b.emit_apply(eh, ApplyTarget::Indirect, &[ehp[0]], from_ref(&st_f), sp())?;
            let (_, s2) =
                b.emit_apply(eh, ApplyTarget::Indirect, &[ehp[0]], from_ref(&st_f), sp())?;
            push(&mut b, eh, io, s1[0])?;
            push(&mut b, eh, io, s2[0])?;
        }
        4 => {
            let f = id_fid.unwrap_or(FuncId(0));
            let (_, s) =
                b.emit_apply(eh, ApplyTarget::Direct(f), &[ehp[0]], from_ref(&st_f), sp())?;
            push(&mut b, eh, io, s[0])?;
        }
        _ => {}
    }
    let hz = int(&mut b, eh, 1)?;
    b.set_region_results(eh, &[hz])?;
    let (arms, def_arm) = if mode == 2 {
        (Vec::new(), Some(eh))
    } else {
        (
            vec![ElseArm {
                atom: err_a,
                handler: eh,
            }],
            None,
        )
    };
    let (_, eo) = b.emit_else_handle(mr, eb, &arms, def_arm, &[], from_ref(&int_f), sp())?;
    b.set_region_results(mr, &[eo[0]])?;
    Ok((b.finish(), i))
}

/// `P3b`: polymorphic helper `mk_else(x: Unknown) -> Unknown` whose `ElseBody` returns `x`
/// (`Unknown`) and whose `ElseHandler` returns `params[0]: Unknown`, called from `main` with
/// `State(io)` (or `Int` control). Uniquely kills disabling `cls_concrete_non_state[p0]` in
/// `mark_initial_non_token_origins`.
fn build_else_p0_poly_return(as_state: bool) -> Built {
    let mut i = Interner::new();
    let io = i.intern("io");
    let err_a = i.intern("err");
    let unk_f = EdgeFact::unknown();
    let mut b = ModuleBuilder::new();
    let (hf, hr, hp) = b.begin_function(
        i.intern("mk_else"),
        &[ParamSpec::new(unk_f.clone())],
        false,
        sp(),
    )?;
    let (eb, ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(unk_f.clone())])?;
    b.set_region_results(eb, &[ep[0]])?;
    let (eh, ehp) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(unk_f.clone())],
    )?;
    b.set_region_results(eh, &[ehp[0]])?;
    let arms = [ElseArm {
        atom: err_a,
        handler: eh,
    }];
    let (_, eo) = b.emit_else_handle(hr, eb, &arms, None, &[hp[0]], from_ref(&unk_f), sp())?;
    b.set_region_results(hr, &[eo[0]])?;
    let arg_f = if as_state {
        EdgeFact::typed(ZirType::State(io))
    } else {
        EdgeFact::typed(ZirType::Int)
    };
    let (mf, mr, mp) = b.begin_function(
        i.intern("main"),
        &[ParamSpec::new(arg_f.clone())],
        true,
        sp(),
    )?;
    b.set_entry(mf);
    let (_, mo) = b.emit_apply(
        mr,
        ApplyTarget::Direct(hf),
        &[mp[0]],
        from_ref(&arg_f),
        sp(),
    )?;
    let res = if as_state {
        push(&mut b, mr, io, mo[0])?
    } else {
        mo[0]
    };
    b.set_region_results(mr, &[res])?;
    Ok((b.finish(), i))
}

#[test]
fn r10_u1_else_handler_atom_param_origin_rejected_all_three() -> TestRes {
    assert_accepted_all_three(build_else_p0_probe(0), "else_p0_atom_ctl")?;
    for (mode, label) in [
        (1, "P1_else_arm_state"),
        (2, "P1b_default_arm_state"),
        (3, "P2_else_arm_state_fn"),
        (4, "P3_else_arm_unk_id_state"),
    ] {
        assert_rejected_all_three(build_else_p0_probe(mode), ORIGIN, label)?;
    }
    assert_accepted_all_three(build_else_p0_poly_return(false), "P3b_int_ctl")?;
    assert_rejected_all_three(
        build_else_p0_poly_return(true),
        BAD_IN,
        "P3b_poly_ret_state",
    )
}

/// `R10-U2` `Apply::Indirect` callee `ins[0]` probes:
/// `P4` (direct `State(io)` as callee), `P5` (poly `call_twice(f: Unknown) -> f` with `State(io)`),
/// `P5b` (`id_unk(s: State(io)) -> Unknown` used as callee in `main`), plus controls.
#[test]
fn r10_u2_apply_indirect_callee_state_slot_rejected_all_three() -> TestRes {
    // P4: direct State(io) passed as callee `ins[0]` of `Apply::Indirect`.
    for state_callee in [false, true] {
        let mut i = Interner::new();
        let io = i.intern("io");
        let st_f = EdgeFact::typed(ZirType::State(io));
        let int_f = EdgeFact::typed(ZirType::Int);
        let fn_f = EdgeFact::typed(ZirType::Function {
            params: Vec::new(),
            results: vec![ZirType::Int],
        });
        let mut b = ModuleBuilder::new();
        let c_fact = if state_callee { st_f.clone() } else { fn_f };
        let (mf, mr, mp) = b.begin_function(
            i.intern("main"),
            &[ParamSpec::new(c_fact), ParamSpec::new(st_f)],
            true,
            sp(),
        )?;
        b.set_entry(mf);
        b.emit_apply(mr, ApplyTarget::Indirect, &[mp[0]], from_ref(&int_f), sp())?;
        b.emit_apply(mr, ApplyTarget::Indirect, &[mp[0]], from_ref(&int_f), sp())?;
        let out = push(&mut b, mr, io, if state_callee { mp[0] } else { mp[1] })?;
        b.set_region_results(mr, &[out])?;
        if state_callee {
            assert_rejected_all_three(Ok((b.finish(), i)), OPAQUE, "P4_state_as_callee")?;
        } else {
            assert_accepted_all_three(Ok((b.finish(), i)), "P4_fn_callee_ctl")?;
        }
    }

    // P5: polymorphic `call_twice(f: Unknown) -> Unknown` instantiated with `State(io)` vs `Fn`.
    for state_arg in [false, true] {
        let mut i = Interner::new();
        let io = i.intern("io");
        let st_f = EdgeFact::typed(ZirType::State(io));
        let int_f = EdgeFact::typed(ZirType::Int);
        let unk_f = EdgeFact::unknown();
        let fn_f = EdgeFact::typed(ZirType::Function {
            params: Vec::new(),
            results: vec![ZirType::Int],
        });
        let mut b = ModuleBuilder::new();
        let (cf, cr, cp) = b.begin_function(
            i.intern("call_twice"),
            &[ParamSpec::new(unk_f.clone())],
            false,
            sp(),
        )?;
        b.emit_apply(cr, ApplyTarget::Indirect, &[cp[0]], from_ref(&int_f), sp())?;
        b.emit_apply(cr, ApplyTarget::Indirect, &[cp[0]], from_ref(&int_f), sp())?;
        b.set_region_results(cr, &[cp[0]])?;
        let a_fact = if state_arg { st_f.clone() } else { fn_f };
        let (mf, mr, mp) = b.begin_function(
            i.intern("main"),
            &[ParamSpec::new(a_fact.clone())],
            true,
            sp(),
        )?;
        b.set_entry(mf);
        let (_, r) = b.emit_apply(
            mr,
            ApplyTarget::Direct(cf),
            &[mp[0]],
            from_ref(&a_fact),
            sp(),
        )?;
        let res = if state_arg {
            push(&mut b, mr, io, r[0])?
        } else {
            r[0]
        };
        b.set_region_results(mr, &[res])?;
        if state_arg {
            assert_rejected_all_three(Ok((b.finish(), i)), BAD_IN, "P5_poly_call_twice_state")?;
        } else {
            assert_accepted_all_three(Ok((b.finish(), i)), "P5_poly_call_twice_fn_ctl")?;
        }
    }

    // P5b: `id_unk(s: State(io)) -> u: Unknown`, then `Apply::Indirect([u])`.
    {
        let mut i = Interner::new();
        let io = i.intern("io");
        let st_f = EdgeFact::typed(ZirType::State(io));
        let int_f = EdgeFact::typed(ZirType::Int);
        let unk_f = EdgeFact::unknown();
        let mut b = ModuleBuilder::new();
        let (idf, idr, idp) = b.begin_function(
            i.intern("id_unk"),
            &[ParamSpec::new(unk_f.clone())],
            false,
            sp(),
        )?;
        b.set_region_results(idr, &[idp[0]])?;
        let (mf, mr, mp) =
            b.begin_function(i.intern("main"), &[ParamSpec::new(st_f)], true, sp())?;
        b.set_entry(mf);
        let (_, u) = b.emit_apply(
            mr,
            ApplyTarget::Direct(idf),
            &[mp[0]],
            from_ref(&unk_f),
            sp(),
        )?;
        let (_, o) = b.emit_apply(mr, ApplyTarget::Indirect, &[u[0]], from_ref(&int_f), sp())?;
        b.set_region_results(mr, &[o[0]])?;
        assert_rejected_all_three(Ok((b.finish(), i)), OPAQUE, "P5b_unk_state_as_callee")?;
    }
    Ok(())
}

/// `R10-U6`: `P10` (`fn_sig_has_unknown` container walk across all 7 containers) +
/// `R10-C4` survivor witnesses (`V1`/`V2`/`V15`, `V16`, `V7`, `V14`).
#[test]
fn r10_u6_p10_containers_and_r10_c4_survivors_all_three() -> TestRes {
    // 1. P10: escaping lambda signature wrapping `Function{[Unknown|Int]->[State(io)]}` inside
    //    every container (`Array`, `Set`, `Range`, `Map` value & key slots, `Tuple`, `Union`, `Record`),
    //    plus direct `Map(Unknown, Int) -> State(io)` key-slot check (`R11-U4`).
    for container_kind in 0..9u8 {
        for has_unk in [false, true] {
            let mut i = Interner::new();
            let io = i.intern("io");
            let fld = i.intern("f");
            let slot_ty = if has_unk {
                ZirType::Unknown
            } else {
                ZirType::Int
            };
            let inner = ZirType::Function {
                params: vec![slot_ty.clone()],
                results: vec![ZirType::State(io)],
            };
            let (params, res_ty, ret_param) = if container_kind == 8 {
                let mty = ZirType::Map(Box::new(slot_ty), Box::new(ZirType::Int));
                (vec![mty, ZirType::State(io)], ZirType::State(io), true)
            } else {
                let wrapped = match container_kind {
                    0 => ZirType::Array(Box::new(inner)),
                    1 => ZirType::Set(Box::new(inner)),
                    2 => ZirType::Range(Box::new(inner)),
                    3 => ZirType::Map(Box::new(ZirType::Int), Box::new(inner)),
                    4 => ZirType::Map(Box::new(inner), Box::new(ZirType::Int)),
                    5 => ZirType::Tuple(vec![inner, ZirType::Int]),
                    6 => ZirType::Union(vec![inner, ZirType::Int]),
                    _ => ZirType::Record(vec![(fld, inner)]),
                };
                (vec![wrapped], ZirType::Int, false)
            };
            let outer = ZirType::Function {
                params: params.clone(),
                results: vec![res_ty],
            };
            let pspecs: Vec<ParamSpec> = params
                .into_iter()
                .map(|t| ParamSpec::new(EdgeFact::typed(t)))
                .collect();
            let mut b = ModuleBuilder::new();
            let (mf, mr, _) = b.begin_function(i.intern("main"), &[], true, sp())?;
            b.set_entry(mf);
            let (lb, lp) = b.create_region(RegionKind::Lambda, &pspecs)?;
            let rv = if ret_param {
                lp[1]
            } else {
                int(&mut b, lb, 0)?
            };
            b.set_region_results(lb, &[rv])?;
            let (_, lam) = b.emit_lambda(
                mr,
                lb,
                lp.len() as u32,
                1,
                &[],
                EdgeFact::typed(outer),
                sp(),
            )?;
            b.set_region_results(mr, &[lam])?;
            let lbl = format!("P10_container={container_kind}_unk={has_unk}");
            if has_unk {
                assert_rejected_all_three(Ok((b.finish(), i)), ESC_SIG, &lbl)?;
            } else {
                assert_accepted_all_three(Ok((b.finish(), i)), &lbl)?;
            }
        }
    }
    // 1b. `fn_type_has_state` Map key-slot guard: top-level `Map(Fn{[Int]->[State(io)|Int]}, Int)`
    //     widened via `LoadParam(0) -> Unknown` must reject when the key function mentions `State`.
    for key_has_state in [false, true] {
        let mut i = Interner::new();
        let io = i.intern("io");
        let key_fn = ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![if key_has_state {
                ZirType::State(io)
            } else {
                ZirType::Int
            }],
        };
        let map_ty = ZirType::Map(Box::new(key_fn), Box::new(ZirType::Int));
        let mut b = ModuleBuilder::new();
        let (mf, mr, _) = b.begin_function(
            i.intern("main"),
            &[ParamSpec::new(EdgeFact::typed(map_ty))],
            true,
            sp(),
        )?;
        b.set_entry(mf);
        let (_, lp) = b.emit_load_param(mr, 0, EdgeFact::unknown(), sp())?;
        b.set_region_results(mr, &[lp])?;
        if key_has_state {
            assert_rejected_all_three(Ok((b.finish(), i)), ESC_SIG, "R12_N2_map_key_fn_state")?;
        } else {
            assert_accepted_all_three(Ok((b.finish(), i)), "R12_N2_map_key_fn_int_ctl")?;
        }
    }

    // 2. V1/V2/V15 (`state_slot_type_mismatch::unk_into_union` via `is_slot_ty_mismatch`):
    //    `main(x: Unknown)` casting `x` into `Union([State(io), Int])` via LoadParam & Gamma.
    for use_gamma in [false, true] {
        let mut i = Interner::new();
        let io = i.intern("io");
        let u_st = EdgeFact::typed(ZirType::Union(vec![ZirType::State(io), ZirType::Int]));
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let mut b = ModuleBuilder::new();
        let (mf, mr, mp) = b.begin_function(
            i.intern("main"),
            &[ParamSpec::new(EdgeFact::unknown())],
            true,
            sp(),
        )?;
        b.set_entry(mf);
        let out = if use_gamma {
            let (_, ct) = b.emit_const(mr, ConstVal::Bool(true), bool_f, sp())?;
            let (gb, gp) =
                b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(u_st.clone())])?;
            b.set_region_results(gb, &[gp[0]])?;
            b.emit_gamma(mr, ct, &[mp[0]], &[gb], from_ref(&u_st), sp())?
                .1[0]
        } else {
            b.emit_load_param(mr, 0, u_st, sp())?.1
        };
        b.set_region_results(mr, &[out])?;
        let needle = if use_gamma { BAD_IN } else { BAD_OUT };
        assert_rejected_all_three(
            Ok((b.finish(), i)),
            needle,
            &format!("V1_V2_V15_unk_into_union_gamma={use_gamma}"),
        )?;
    }

    // 3. V16 (`check_fn_sig_slot` line 455 `state_slot_type_mismatch`):
    //    opaque `Apply::Indirect([f: Function{[Union([State, Int])]->[Int]}, x: Unknown])`.
    {
        let mut i = Interner::new();
        let io = i.intern("io");
        let u_st_ty = ZirType::Union(vec![ZirType::State(io), ZirType::Int]);
        let fn_f = EdgeFact::typed(ZirType::Function {
            params: vec![u_st_ty],
            results: vec![ZirType::Int],
        });
        let int_f = EdgeFact::typed(ZirType::Int);
        let mut b = ModuleBuilder::new();
        let (mf, mr, mp) = b.begin_function(
            i.intern("main"),
            &[ParamSpec::new(fn_f), ParamSpec::new(EdgeFact::unknown())],
            true,
            sp(),
        )?;
        b.set_entry(mf);
        let (_, o) = b.emit_apply(
            mr,
            ApplyTarget::Indirect,
            &[mp[0], mp[1]],
            from_ref(&int_f),
            sp(),
        )?;
        b.set_region_results(mr, &[o[0]])?;
        assert_rejected_all_three(Ok((b.finish(), i)), BAD_IN, "V16_opaque_fn_unk_into_union")?;
    }

    // 4. V7 (`fn_type_has_state(ty)` in `check_escaping_lambda_state`):
    //    escaping lambda `|x: Int| -> 0` (body_has_state == false) annotated with extra
    //    result arity `Function{[Int] -> [Int, State(io)]}`.
    {
        let mut i = Interner::new();
        let io = i.intern("io");
        let int_f = EdgeFact::typed(ZirType::Int);
        let bad_sig = EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int, ZirType::State(io)],
        });
        let mut b = ModuleBuilder::new();
        let (mf, mr, _) = b.begin_function(i.intern("main"), &[], true, sp())?;
        b.set_entry(mf);
        let (lb, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f)])?;
        let z = int(&mut b, lb, 0)?;
        b.set_region_results(lb, &[z])?;
        let (_, lam) = b.emit_lambda(mr, lb, 1, 1, &[], bad_sig, sp())?;
        b.set_region_results(mr, &[lam])?;
        assert_rejected_all_three(Ok((b.finish(), i)), ESC_SIG, "V7_esc_lam_extra_state_res")?;
    }

    // 5. V14 (`mark_concrete_non_state(out)` on opaque `Apply::Indirect`):
    //    `hof(f: Unknown) -> Unknown = f()` called from `main(f: Unknown)` expecting `State(io)`.
    for expect_state in [false, true] {
        let mut i = Interner::new();
        let io = i.intern("io");
        let unk_f = EdgeFact::unknown();
        let mut b = ModuleBuilder::new();
        let (hf, hr, hp) = b.begin_function(
            i.intern("hof"),
            &[ParamSpec::new(unk_f.clone())],
            false,
            sp(),
        )?;
        let (_, ho) = b.emit_apply(hr, ApplyTarget::Indirect, &[hp[0]], from_ref(&unk_f), sp())?;
        b.set_region_results(hr, &[ho[0]])?;
        let (mf, mr, mp) =
            b.begin_function(i.intern("main"), &[ParamSpec::new(unk_f)], true, sp())?;
        b.set_entry(mf);
        let out_f = if expect_state {
            EdgeFact::typed(ZirType::State(io))
        } else {
            EdgeFact::typed(ZirType::Int)
        };
        let (_, mo) = b.emit_apply(
            mr,
            ApplyTarget::Direct(hf),
            &[mp[0]],
            from_ref(&out_f),
            sp(),
        )?;
        let res = if expect_state {
            push(&mut b, mr, io, mo[0])?
        } else {
            mo[0]
        };
        b.set_region_results(mr, &[res])?;
        if expect_state {
            assert_rejected_all_three(Ok((b.finish(), i)), BAD_OUT, "V14_opaque_out_as_state")?;
        } else {
            assert_accepted_all_three(Ok((b.finish(), i)), "V14_opaque_out_int_ctl")?;
        }
    }
    Ok(())
}

/// Exercises `R10-U4` `validate_must_consume` set-handling paths: single-branch nested `Gamma`
/// (in-place `partition_region_vals`), small-to-large `mark_all_once` / `union_val_sets` swaps,
/// equal-size disjoint-branch `Gamma` mismatch, and asymmetric `consumed_outer` vs `returned_outer`.
#[test]
fn r10_u4_must_consume_nested_gamma_and_branch_set_paths() -> TestRes {
    let mut i = Interner::new();
    let tag = i.intern("StoreTxn");
    let commit_sym = i.intern("commit");
    let st_f = EdgeFact::typed(ZirType::State(tag));
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let spec = MustConsumeSpec {
        resource_tag: tag,
        consumers: vec![commit_sym],
        else_msg: "commit StoreTxn".to_string(),
        on_abort: None,
    };

    // 1. Parent commits t0, then 3-deep single-branch Gamma consumes t1,t2 and returns t3,t4,t5
    //    (hits single-branch fast path, in-place partition, `toks.len() > set.len()` swap, and
    //    `consumed_set.len() < returned_only.len()` + `union_val_sets` swap).
    {
        let mut b = ModuleBuilder::new();
        let (cf, cr, _) =
            b.begin_function(commit_sym, &[ParamSpec::new(st_f.clone())], false, sp())?;
        let cz = int(&mut b, cr, 0)?;
        b.set_region_results(cr, &[cz])?;
        let (mf, mr, mp) = b.begin_function(
            i.intern("main"),
            &[
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(st_f.clone()),
                ParamSpec::new(st_f.clone()),
                ParamSpec::new(st_f.clone()),
                ParamSpec::new(st_f.clone()),
                ParamSpec::new(st_f.clone()),
                ParamSpec::new(st_f.clone()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(mf);
        b.emit_apply(
            mr,
            ApplyTarget::Direct(cf),
            &[mp[1]],
            from_ref(&int_f),
            sp(),
        )?;
        let ret_fs = [st_f.clone(), st_f.clone(), st_f.clone()];
        let (inner, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.emit_apply(
            inner,
            ApplyTarget::Direct(cf),
            &[mp[2]],
            from_ref(&int_f),
            sp(),
        )?;
        b.emit_apply(
            inner,
            ApplyTarget::Direct(cf),
            &[mp[3]],
            from_ref(&int_f),
            sp(),
        )?;
        b.set_region_results(inner, &[mp[4], mp[5], mp[6]])?;
        let mut cur = inner;
        for lvl in 0..3 {
            let host = if lvl == 2 {
                mr
            } else {
                b.create_region(RegionKind::GammaBranch, &[])?.0
            };
            let (_, go) = b.emit_gamma(host, mp[0], &[], &[cur], &ret_fs, sp())?;
            b.set_region_results(host, &go)?;
            cur = host;
        }
        let m = b.finish();
        validate_module(&m)?;
        validate_must_consume(&m, from_ref(&spec)).map_err(|e| format!("{e:?}"))?;
    }

    // 2. 2-branch Gamma with equal-size disjoint consumed sets (`br0` consumes t0, `br1` consumes
    //    t1) + asymmetric `consumed_set.len() >= returned_only.len()` (br0 consumes t0,t2 & returns t1).
    {
        let mut b = ModuleBuilder::new();
        let (cf, cr, _) =
            b.begin_function(commit_sym, &[ParamSpec::new(st_f.clone())], false, sp())?;
        let cz = int(&mut b, cr, 0)?;
        b.set_region_results(cr, &[cz])?;
        let (mf, mr, mp) = b.begin_function(
            i.intern("main"),
            &[
                ParamSpec::new(bool_f),
                ParamSpec::new(st_f.clone()),
                ParamSpec::new(st_f.clone()),
                ParamSpec::new(st_f.clone()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(mf);
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.emit_apply(
            b0,
            ApplyTarget::Direct(cf),
            &[mp[1]],
            from_ref(&int_f),
            sp(),
        )?;
        b.emit_apply(
            b0,
            ApplyTarget::Direct(cf),
            &[mp[3]],
            from_ref(&int_f),
            sp(),
        )?;
        b.set_region_results(b0, &[mp[2]])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.emit_apply(
            b1,
            ApplyTarget::Direct(cf),
            &[mp[2]],
            from_ref(&int_f),
            sp(),
        )?;
        b.emit_apply(
            b1,
            ApplyTarget::Direct(cf),
            &[mp[3]],
            from_ref(&int_f),
            sp(),
        )?;
        b.set_region_results(b1, &[mp[1]])?;
        let (_, go) = b.emit_gamma(mr, mp[0], &[], &[b0, b1], from_ref(&st_f), sp())?;
        b.set_region_results(mr, &go)?;
        let m = b.finish();
        validate_module(&m)?;
        let errs = validate_must_consume(&m, from_ref(&spec))
            .err()
            .unwrap_or_default();
        assert!(
            errs.iter()
                .any(|v| v.kind == ConsumeViolationKind::BranchConsumptionMismatch),
            "disjoint equal-size Gamma branches must report BranchConsumptionMismatch, got {errs:?}"
        );
    }

    // 3. `R11-U1` ElseHandle paths: (0) 0-arm ElseHandle consuming tx in body -> `Ok(())`;
    //    (1) body consumes tx while handler returns tx -> `DoubleConsumed`;
    //    (2) 4-arm ElseHandle with body consuming 3 tokens -> exact 3 mismatches (not 12).
    for mode in 0..3u8 {
        let mut b = ModuleBuilder::new();
        let (cf, cr, _) =
            b.begin_function(commit_sym, &[ParamSpec::new(st_f.clone())], false, sp())?;
        let cz = int(&mut b, cr, 0)?;
        b.set_region_results(cr, &[cz])?;
        let n_toks = if mode == 2 { 3 } else { 1 };
        let ps: Vec<ParamSpec> = (0..n_toks).map(|_| ParamSpec::new(st_f.clone())).collect();
        let (mf, mr, mp) = b.begin_function(i.intern("main"), &ps, true, sp())?;
        b.set_entry(mf);
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let mut last = int(&mut b, eb, 0)?;
        for &tok in &mp {
            last = b
                .emit_apply(eb, ApplyTarget::Direct(cf), &[tok], from_ref(&int_f), sp())?
                .1[0];
        }
        b.set_region_results(eb, &[last])?;
        let n_arms = match mode {
            0 => 0usize,
            1 => 1,
            _ => 4,
        };
        let mut arms = Vec::with_capacity(n_arms);
        for a in 0..n_arms {
            let (eh, _) = b.create_region(
                RegionKind::ElseHandler,
                &[ParamSpec::new(EdgeFact::unknown())],
            )?;
            let rv = if mode == 1 {
                mp[0]
            } else {
                int(&mut b, eh, 0)?
            };
            b.set_region_results(eh, &[rv])?;
            arms.push(ElseArm {
                atom: i.intern(&format!("e_{mode}_{a}")),
                handler: eh,
            });
        }
        let out_f = if mode == 1 {
            EdgeFact::unknown()
        } else {
            int_f.clone()
        };
        let (_, eo) = b.emit_else_handle(mr, eb, &arms, None, &[], from_ref(&out_f), sp())?;
        b.set_region_results(mr, &eo)?;
        let m = b.finish();
        if mode != 1 {
            validate_module(&m)?;
        }
        let res = validate_must_consume(&m, from_ref(&spec));
        match mode {
            0 => res.map_err(|e| format!("{e:?}"))?,
            1 => assert!(
                res.err()
                    .unwrap_or_default()
                    .iter()
                    .any(|v| v.kind == ConsumeViolationKind::DoubleConsumed)
            ),
            _ => assert_eq!(
                res.err()
                    .unwrap_or_default()
                    .iter()
                    .filter(|v| v.kind == ConsumeViolationKind::BranchConsumptionMismatch)
                    .count(),
                3
            ),
        }
    }
    Ok(())
}
