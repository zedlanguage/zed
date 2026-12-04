#![forbid(unsafe_code)]
//! Round-6 (`R6-05`) non-vacuous negative and positive port-state linearity
//! regression tests covering:
//! - `(a)` `Lambda` non-`Unknown` (`Unit`) capture into `State(port)` or child-consumed
//!   capture parameters (`C3-D1`), plus legitimate explicit call-parameter control.
//! - `(b)` Reverse child-result `ov -> rv` and `Theta` `pv -> rv` propagation across
//!   `Unknown` boundaries on `Gamma`, `Theta`, and `ElseHandle` (`O2`/`A05b`/`C3-D2`),
//!   plus legitimate single linear transfers.
//! - `(c)` Inter-procedural direct `Apply` bidirectional `Unknown <-> State(port)`
//!   propagation across arguments and results (`A05a`/`C3-D3`), plus legitimate transfers.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, ParamSpec, PortOp, PrimOp,
    RegionId, RegionKind, ValueId, ZirError, ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn mk_fn(
    interner: &mut Interner,
    name: &str,
    params: &[EdgeFact],
) -> Result<(ModuleBuilder, FuncId, RegionId, Vec<ValueId>), ZirError> {
    let sp = Span::synthetic();
    let specs: Vec<ParamSpec> = params.iter().cloned().map(ParamSpec::new).collect();
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(interner.intern(name), &specs, true, sp)?;
    b.set_entry(fid);
    Ok((b, fid, rid, ps))
}

#[test]
fn r6_05a_lambda_unit_capture_into_state_or_child_state_rejected_and_call_param_ok() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let p_io = interner.intern("io");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let unit_f = EdgeFact::typed(ZirType::Unit);
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk = EdgeFact::unknown();

    // 1. Negative (C3-D1): Lambda captures `u: Unit` into capture param `lam_ps[1]: State(io)`,
    // consumes it in `PortOp::Push`, and caller invokes the closure twice.
    let (mut b, _, r, ps) = mk_fn(&mut interner, "lam_forge_st", std::slice::from_ref(&int_f))?;
    let (_, u1) = b.emit_const(r, ConstVal::Unit, unit_f.clone(), sp)?;
    let (lb, lps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(st_io.clone())],
    )?;
    let (_, s_out) = b.emit_port_call(
        lb,
        p_io,
        PortOp::Push,
        &[lps[1], lps[0]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(lb, &[s_out[0]])?;
    let (lnid, lam) = b.emit_lambda(r, lb, 1, 1, &[u1], unk.clone(), sp)?;
    let (_, c1) = b.emit_apply(
        r,
        ApplyTarget::Indirect,
        &[lam, ps[0]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    let (_, c2) = b.emit_apply(
        r,
        ApplyTarget::Indirect,
        &[lam, ps[0]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[c1[0], c2[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { region, node, value, reason })
            if region == r && node == lnid && value == lps[1] && reason.contains("capture")
    ));

    // 2. Negative (`consumed_param_indices` branch): Lambda captures `u: Unit` into
    // `lam_ps[1]: Unit` (`state[lam_ps[1]] == false`), then forwards `lam_ps[1]` into a
    // child `Gamma` whose branch param has `State(io)`.
    let (mut b, _, r, ps) = mk_fn(
        &mut interner,
        "lam_child_cap",
        &[bool_f.clone(), int_f.clone()],
    )?;
    let (_, u2) = b.emit_const(r, ConstVal::Unit, unit_f.clone(), sp)?;
    let (lb, lps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(bool_f), ParamSpec::new(unit_f.clone())],
    )?;
    let (gb0, gbp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(st_io.clone())])?;
    b.set_region_results(gb0, &[gbp0[0]])?;
    let (gb1, gbp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(st_io.clone())])?;
    b.set_region_results(gb1, &[gbp1[0]])?;
    let (_, go) = b.emit_gamma(
        lb,
        lps[0],
        &[lps[1]],
        &[gb0, gb1],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(lb, &[go[0]])?;
    let (lnid2, lam2) = b.emit_lambda(r, lb, 1, 1, &[u2], unk.clone(), sp)?;
    let _ = ps;
    b.set_region_results(r, &[lam2])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { region, node, value, reason })
            if region == r && node == lnid2 && value == lps[1] && reason.contains("capture")
    ));

    // 3. Positive control: Lambda takes `State(io)` as an explicit call parameter (`idx = 0 < 1`)
    // and captures pure `Int` in `lam_ps[1]`, invoked once with linear state.
    let (mut b, _, r, ps) = mk_fn(
        &mut interner,
        "lam_call_param_ok",
        &[st_io.clone(), int_f.clone()],
    )?;
    let (lb, lps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(st_io.clone()), ParamSpec::new(int_f)],
    )?;
    let (_, s_next) = b.emit_port_call(
        lb,
        p_io,
        PortOp::Push,
        &[lps[0], lps[1]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(lb, &[s_next[0]])?;
    let fn_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::State(p_io)],
        results: vec![ZirType::State(p_io)],
    });
    let (_, lam_ok) = b.emit_lambda(r, lb, 1, 1, &[ps[1]], fn_ty, sp)?;
    let (_, res) = b.emit_apply(
        r,
        ApplyTarget::Indirect,
        &[lam_ok, ps[0]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[res[0]])?;
    validate_module(&b.finish())?;
    Ok(())
}

#[test]
fn r6_05b_reverse_child_result_propagation_gamma_theta_else_and_controls() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let p_io = interner.intern("io");
    let err_a = interner.intern("err_a");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let int_f = EdgeFact::typed(ZirType::Int);
    let unk = EdgeFact::unknown();

    // 1. Negative (O2): Gamma(cond, [x: Unknown]) -> (State(io), State(io)) with `[p0, p0]`.
    let (mut b, _, r, ps) = mk_fn(&mut interner, "g_dup_res", &[bool_f.clone(), unk.clone()])?;
    let (b0, bp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(b0, &[bp0[0], bp0[0]])?;
    let (b1, bp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(b1, &[bp1[0], bp1[0]])?;
    let (_, go) = b.emit_gamma(
        r,
        ps[0],
        &[ps[1]],
        &[b0, b1],
        &[st_io.clone(), st_io.clone()],
        sp,
    )?;
    b.set_region_results(r, &[go[0], go[1]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { region, value, reason, .. })
            if region == b0 && value == bp0[0] && reason.contains("duplicate")
    ));

    // 2. Negative (A05b): Gamma(cond, [x: Unknown]) -> State(io) returning `[x, o0]` in parent.
    let (mut b, _, r, ps) = mk_fn(&mut interner, "g_ret_both", &[bool_f.clone(), unk.clone()])?;
    let (b0, bp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(b0, &[bp0[0]])?;
    let (b1, bp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(b1, &[bp1[0]])?;
    let (_, go) = b.emit_gamma(
        r,
        ps[0],
        &[ps[1]],
        &[b0, b1],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[ps[1], go[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { region, value, reason, .. })
            if region == r && value == ps[1] && reason.contains("already-consumed")
    ));

    // 3. Negative (C3-D2): `s_unk: Unknown` forwarded into two `-> State(io)` Gammas + TupleMake.
    let (mut b, _, r, ps) = mk_fn(&mut interner, "g_two_pack", &[bool_f.clone(), unk.clone()])?;
    let mut g_outs = Vec::new();
    for _ in 0..2 {
        let (ba, bpa) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
        b.set_region_results(ba, &[bpa[0]])?;
        let (bb, bpb) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
        b.set_region_results(bb, &[bpb[0]])?;
        let (_, g) = b.emit_gamma(
            r,
            ps[0],
            &[ps[1]],
            &[ba, bb],
            std::slice::from_ref(&st_io),
            sp,
        )?;
        g_outs.push(g[0]);
    }
    let (_, tup) = b.emit_prim(r, PrimOp::TupleMake, &[ps[1], ps[1]], unk.clone(), sp)?;
    b.set_region_results(r, &[g_outs[0], g_outs[1], tup])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));

    // 4. Negative (Theta `ov -> rv` & `pv -> rv`):
    // 4a. Theta `Unknown` body results duplicated into `(State(io), State(io))` outputs.
    let (mut b, _, r, ps) = mk_fn(&mut interner, "th_dup_out", &[unk.clone(), unk.clone()])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
    )?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(tb, &[cf, tp[0], tp[0]])?;
    let (_, to) = b.emit_theta(r, tb, &[ps[0], ps[1]], &[st_io.clone(), st_io.clone()], sp)?;
    b.set_region_results(r, &[to[0], to[1]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { region, value, reason, .. })
            if region == tb && value == tp[0] && reason.contains("duplicate")
    ));

    // 4b. Theta `pv: State(io)` back-edge marks `rv: Unknown` (from `tp[1]: Unknown`) as state,
    // rejecting `TupleMake(tp[1], tp[1])`.
    let (mut b, _, r, ps) = mk_fn(&mut interner, "th_back_rev", &[st_io.clone(), unk.clone()])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(st_io.clone()), ParamSpec::new(unk.clone())],
    )?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?;
    let (_, z0) = b.emit_const(tb, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let _ = b.emit_port_call(
        tb,
        p_io,
        PortOp::Push,
        &[tp[0], z0],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    let (tnid, packed) = b.emit_prim(tb, PrimOp::TupleMake, &[tp[1], tp[1]], unk.clone(), sp)?;
    b.set_region_results(tb, &[cf, tp[1], packed])?;
    let (_, to) = b.emit_theta(r, tb, &[ps[0], ps[1]], &[unk.clone(), unk.clone()], sp)?;
    b.set_region_results(r, &[to[0], to[1]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { region, node, value, reason })
            if region == tb && node == tnid && value == tp[1] && reason.contains("data primitives")
    ));

    // 5. Negative (ElseHandle `Unknown` result duplicated into `(State(io), State(io))`).
    let (mut b, _, r, ps) = mk_fn(&mut interner, "eh_dup_out", std::slice::from_ref(&unk))?;
    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(eb, &[ebp[0], ebp[0]])?;
    let (ea, eap) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(err_a)))),
            ParamSpec::new(unk.clone()),
        ],
    )?;
    b.set_region_results(ea, &[eap[1], eap[1]])?;
    let (_, eo) = b.emit_else_handle(
        r,
        eb,
        &[ElseArm {
            atom: err_a,
            handler: ea,
        }],
        None,
        &[ps[0]],
        &[st_io.clone(), st_io.clone()],
        sp,
    )?;
    b.set_region_results(r, &[eo[0], eo[1]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { region, value, reason, .. })
            if region == eb && value == ebp[0] && reason.contains("duplicate")
    ));

    // 6. Positive controls: legitimate single linear transfers across Gamma, Theta, ElseHandle.
    let (mut b, _, r, ps) = mk_fn(
        &mut interner,
        "ctrl_linear_ok",
        &[bool_f.clone(), unk.clone(), int_f],
    )?;
    let (b0, bp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(b0, &[bp0[0]])?;
    let (b1, bp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(b1, &[bp1[0]])?;
    let (_, g_st) = b.emit_gamma(
        r,
        ps[0],
        &[ps[1]],
        &[b0, b1],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(unk.clone())])?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bool_f, sp)?;
    b.set_region_results(tb, &[cf, tp[0]])?;
    let (_, th_st) = b.emit_theta(r, tb, &[g_st[0]], std::slice::from_ref(&st_io), sp)?;
    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(eb, &[ebp[0]])?;
    let (ea, eap) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(err_a)))),
            ParamSpec::new(unk),
        ],
    )?;
    b.set_region_results(ea, &[eap[1]])?;
    let (_, eh_st) = b.emit_else_handle(
        r,
        eb,
        &[ElseArm {
            atom: err_a,
            handler: ea,
        }],
        None,
        &[th_st[0]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    let (_, final_st) = b.emit_port_call(
        r,
        p_io,
        PortOp::Push,
        &[eh_st[0], ps[2]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[final_st[0]])?;
    validate_module(&b.finish())?;
    Ok(())
}

#[test]
fn r6_05c_direct_apply_interprocedural_propagation_and_linear_controls() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let p_io = interner.intern("io");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let unk = EdgeFact::unknown();

    // 1. Negative (A05a): caller passes `State(io)` to `callee(u: Unknown)` packing `[u, u]`.
    let (mut b, _, r, ps) = mk_fn(&mut interner, "caller_a05a", std::slice::from_ref(&st_io))?;
    let (cfid, cr, cps) = b.begin_function(
        interner.intern("pack_unk"),
        &[ParamSpec::new(unk.clone())],
        false,
        sp,
    )?;
    let (pnid, ptup) = b.emit_prim(cr, PrimOp::TupleMake, &[cps[0], cps[0]], unk.clone(), sp)?;
    b.set_region_results(cr, &[ptup])?;
    let (_, out) = b.emit_apply(
        r,
        ApplyTarget::Direct(cfid),
        &[ps[0]],
        std::slice::from_ref(&unk),
        sp,
    )?;
    b.set_region_results(r, &[out[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { region, node, value, reason })
            if region == cr && node == pnid && value == cps[0] && reason.contains("data primitives")
    ));

    // 2. Negative (C3-D3): `caller(u: Unknown, x: Int)` invokes `sink(p: State(io), x: Int)` twice.
    let (mut b, _, r, ps) = mk_fn(&mut interner, "caller_c3d3", &[unk.clone(), int_f.clone()])?;
    let (sfid, sr, sps) = b.begin_function(
        interner.intern("sink"),
        &[ParamSpec::new(st_io.clone()), ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, sout) = b.emit_port_call(
        sr,
        p_io,
        PortOp::Push,
        &[sps[0], sps[1]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(sr, &[sout[0]])?;
    let (_, c1) = b.emit_apply(
        r,
        ApplyTarget::Direct(sfid),
        &[ps[0], ps[1]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    let (cnid2, c2) = b.emit_apply(
        r,
        ApplyTarget::Direct(sfid),
        &[ps[0], ps[1]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[c1[0], c2[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { region, node, value, reason })
            if region == r && node == cnid2 && value == ps[0] && reason.contains("more than once")
    ));

    // 3. Negative (return directions):
    // 3a. `mk() -> Unknown` returns `State(io)`, caller packs `TupleMake(o, o)`.
    let (mut b, _, r, _) = mk_fn(&mut interner, "caller_ret_pack", &[])?;
    let (mfid, mr, _) = b.begin_function(interner.intern("mk"), &[], false, sp)?;
    let (_, u) = b.emit_const(mr, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, rd) = b.emit_port_call(
        mr,
        p_io,
        PortOp::Read,
        &[u],
        &[int_f.clone(), st_io.clone()],
        sp,
    )?;
    b.set_region_results(mr, &[rd[1]])?;
    let (_, o) = b.emit_apply(
        r,
        ApplyTarget::Direct(mfid),
        &[],
        std::slice::from_ref(&unk),
        sp,
    )?;
    let (tnid, tup) = b.emit_prim(r, PrimOp::TupleMake, &[o[0], o[0]], unk.clone(), sp)?;
    b.set_region_results(r, &[tup])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { region, node, value, .. })
            if region == r && node == tnid && value == o[0]
    ));

    // 3b. `dup(x: Unknown) -> (Unknown, Unknown)` returns `[x, x]` into `(State(io), State(io))`.
    let (mut b, _, r, ps) = mk_fn(&mut interner, "caller_ret_dup", std::slice::from_ref(&unk))?;
    let (dfid, dr, dps) = b.begin_function(
        interner.intern("dup_unk"),
        &[ParamSpec::new(unk.clone())],
        false,
        sp,
    )?;
    b.set_region_results(dr, &[dps[0], dps[0]])?;
    let (_, dout) = b.emit_apply(
        r,
        ApplyTarget::Direct(dfid),
        &[ps[0]],
        &[st_io.clone(), st_io.clone()],
        sp,
    )?;
    b.set_region_results(r, &[dout[0], dout[1]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { region, value, reason, .. })
            if region == dr && value == dps[0] && reason.contains("duplicate")
    ));

    // 4. Positive controls: linear transfers `State -> Unknown -> State` across direct `Apply`.
    let (mut b, _, r, ps) = mk_fn(
        &mut interner,
        "apply_linear_ok",
        &[unk.clone(), int_f.clone()],
    )?;
    let (id_fid, id_r, id_ps) = b.begin_function(
        interner.intern("id_unk"),
        &[ParamSpec::new(unk.clone())],
        false,
        sp,
    )?;
    b.set_region_results(id_r, &[id_ps[0]])?;
    let (step_fid, step_r, step_ps) = b.begin_function(
        interner.intern("step_st"),
        &[ParamSpec::new(st_io.clone()), ParamSpec::new(int_f)],
        false,
        sp,
    )?;
    let (_, pushed) = b.emit_port_call(
        step_r,
        p_io,
        PortOp::Push,
        &[step_ps[0], step_ps[1]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(step_r, &[pushed[0]])?;
    let (_, mid) = b.emit_apply(
        r,
        ApplyTarget::Direct(id_fid),
        &[ps[0]],
        std::slice::from_ref(&unk),
        sp,
    )?;
    let (_, done) = b.emit_apply(
        r,
        ApplyTarget::Direct(step_fid),
        &[mid[0], ps[1]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[done[0]])?;
    validate_module(&b.finish())?;
    Ok(())
}

fn assert_port_reason(b: ModuleBuilder, needle: &str) {
    let res = validate_module(&b.finish());
    assert!(
        matches!(res, Err(ZirError::PortStateViolation { reason, .. }) if reason.contains(needle)),
        "expected PortStateViolation containing {needle:?}, got {res:?}"
    );
}

#[test]
fn r7_a04_c01_concrete_non_state_rejected_across_apply_gamma_theta_else_lambda() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let p_io = interner.intern("io");
    let err_a = interner.intern("err_a");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unit_f = EdgeFact::typed(ZirType::Unit);
    let unk = EdgeFact::unknown();

    // 1. Direct Apply: concrete Int -> State(io) formal rejected (A04 Pt 1).
    let (mut b, _, r, ps) = mk_fn(
        &mut interner,
        "caller_int_to_st",
        std::slice::from_ref(&int_f),
    )?;
    let (tfid, tr, tps) = b.begin_function(
        interner.intern("transfer"),
        &[ParamSpec::new(st_io.clone())],
        false,
        sp,
    )?;
    b.set_region_results(tr, &[tps[0]])?;
    let (_, o) = b.emit_apply(
        r,
        ApplyTarget::Direct(tfid),
        &[ps[0]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[o[0]])?;
    assert_port_reason(b, "input 0");

    // 2. Direct Apply: State(io) result -> concrete Int output rejected (MSG_BAD_OUT).
    let (mut b, _, r, ps) = mk_fn(
        &mut interner,
        "caller_st_to_int",
        std::slice::from_ref(&st_io),
    )?;
    let (tfid, tr, tps) = b.begin_function(
        interner.intern("transfer_out"),
        &[ParamSpec::new(st_io.clone())],
        false,
        sp,
    )?;
    b.set_region_results(tr, &[tps[0]])?;
    let (_, o) = b.emit_apply(
        r,
        ApplyTarget::Direct(tfid),
        &[ps[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(r, &[o[0]])?;
    assert_port_reason(b, "state output");

    // 3. Same-SCC self-recursive Apply: Int -> State(io) rejected.
    let (mut b, fid, r, ps) = mk_fn(&mut interner, "rec_bad", &[st_io.clone(), int_f.clone()])?;
    let (_, o) = b.emit_apply(
        r,
        ApplyTarget::Direct(fid),
        &[ps[1], ps[1]],
        &[st_io.clone(), int_f.clone()],
        sp,
    )?;
    b.set_region_results(r, &[o[0], ps[1]])?;
    assert_port_reason(b, "input 0");

    // 4. Gamma: two Const(Unit) -> (State(io), State(io)) rejected (C01(3)).
    let (mut b, _, r, ps) = mk_fn(&mut interner, "g_unit_forge", std::slice::from_ref(&bool_f))?;
    let (_, u1) = b.emit_const(r, ConstVal::Unit, unit_f.clone(), sp)?;
    let (_, u2) = b.emit_const(r, ConstVal::Unit, unit_f.clone(), sp)?;
    let two_st = [ParamSpec::new(st_io.clone()), ParamSpec::new(st_io.clone())];
    let (b0, bp0) = b.create_region(RegionKind::GammaBranch, &two_st)?;
    b.set_region_results(b0, &[bp0[0], bp0[1]])?;
    let (b1, bp1) = b.create_region(RegionKind::GammaBranch, &two_st)?;
    b.set_region_results(b1, &[bp1[0], bp1[1]])?;
    let (_, go) = b.emit_gamma(
        r,
        ps[0],
        &[u1, u2],
        &[b0, b1],
        &[st_io.clone(), st_io.clone()],
        sp,
    )?;
    b.set_region_results(r, &[go[0], go[1]])?;
    assert_port_reason(b, "input 0");

    // 5. Gamma: State(io) used as predicate rejected; Int branch result -> State(io) output rejected.
    let (mut b, _, r, ps) = mk_fn(&mut interner, "g_state_pred", std::slice::from_ref(&st_io))?;
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c0) = b.emit_const(b0, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    b.set_region_results(b0, &[c0])?;
    let (_, go) = b.emit_gamma(r, ps[0], &[], &[b0], std::slice::from_ref(&int_f), sp)?;
    b.set_region_results(r, &[go[0]])?;
    assert_port_reason(b, "input 0");

    let (mut b, _, r, ps) = mk_fn(&mut interner, "g_int_out", std::slice::from_ref(&bool_f))?;
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c42) = b.emit_const(b0, ConstVal::Int(Int::from(42)), int_f.clone(), sp)?;
    b.set_region_results(b0, &[c42])?;
    let (_, go) = b.emit_gamma(r, ps[0], &[], &[b0], std::slice::from_ref(&st_io), sp)?;
    b.set_region_results(r, &[go[0]])?;
    assert_port_reason(b, "state output");

    // 6. Theta: Const(Unit) into explicit State(io) param rejected; State(io) as cond rejected;
    // Const(Unit) into Unknown param consumed as State(io) rejected.
    let (mut b, _, r, _) = mk_fn(&mut interner, "th_unit_explicit_st", &[])?;
    let (_, u) = b.emit_const(r, ConstVal::Unit, unit_f.clone(), sp)?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(st_io.clone())])?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(tb, &[cf, tp[0]])?;
    let (_, to) = b.emit_theta(r, tb, &[u], std::slice::from_ref(&st_io), sp)?;
    b.set_region_results(r, &[to[0]])?;
    assert_port_reason(b, "input 0");

    let (mut b, _, r, ps) = mk_fn(&mut interner, "th_state_cond", std::slice::from_ref(&st_io))?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(st_io.clone())])?;
    let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, s1) = b.emit_port_call(
        tb,
        p_io,
        PortOp::Push,
        &[tp[0], c1],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(tb, &[s1[0], s1[0]])?;
    let (_, to) = b.emit_theta(r, tb, &[ps[0]], std::slice::from_ref(&st_io), sp)?;
    b.set_region_results(r, &[to[0]])?;
    assert_port_reason(b, "state output");

    let (mut b, _, r, _) = mk_fn(&mut interner, "th_unit_unk_consumed", &[])?;
    let (_, u) = b.emit_const(r, ConstVal::Unit, unit_f.clone(), sp)?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(unk.clone())])?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(tb, &[cf, tp[0]])?;
    let (_, to) = b.emit_theta(r, tb, &[u], std::slice::from_ref(&st_io), sp)?;
    b.set_region_results(r, &[to[0]])?;
    assert_port_reason(b, "input 0");

    // 7. ElseHandle: Int into State(io) rejected; LoadParam Int <-> State(io) rejected.
    let (mut b, _, r, ps) = mk_fn(&mut interner, "eh_int_to_st", std::slice::from_ref(&int_f))?;
    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(st_io.clone())])?;
    b.set_region_results(eb, &[ebp[0]])?;
    let (ea, eap) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(err_a)))),
            ParamSpec::new(st_io.clone()),
        ],
    )?;
    b.set_region_results(ea, &[eap[1]])?;
    let (_, eo) = b.emit_else_handle(
        r,
        eb,
        &[ElseArm {
            atom: err_a,
            handler: ea,
        }],
        None,
        &[ps[0]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[eo[0]])?;
    assert_port_reason(b, "input 0");

    let (mut b, _, r, _) = mk_fn(&mut interner, "lp_int_st", std::slice::from_ref(&st_io))?;
    let (_, lp) = b.emit_load_param(r, 0, int_f.clone(), sp)?;
    b.set_region_results(r, &[lp])?;
    assert_port_reason(b, "state output");

    // 8. Lambda CALL param `0 < param_count` typed Int forwarded into Gamma State(io) MUST be rejected!
    let (mut b, _, r, ps) = mk_fn(
        &mut interner,
        "lam_call_param_forge",
        std::slice::from_ref(&bool_f),
    )?;
    let (lb, lps) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f), ParamSpec::new(bool_f)],
    )?;
    let (gb, gbp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(st_io.clone())])?;
    b.set_region_results(gb, &[gbp[0]])?;
    let (_, go) = b.emit_gamma(
        lb,
        lps[1],
        &[lps[0]],
        &[gb],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(lb, &[go[0]])?;
    let (_, lam) = b.emit_lambda(r, lb, 1, 1, &[ps[0]], unk, sp)?;
    b.set_region_results(r, &[lam])?;
    assert_port_reason(b, "input 0");
    Ok(())
}

#[test]
fn r7_c01_type_has_state_indirect_function_and_known_lambda_checks() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let p_io = interner.intern("io");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let unk = EdgeFact::unknown();
    let fn_st = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::State(p_io)],
        results: vec![ZirType::State(p_io)],
    });

    // 1. C01(1)+(2): Zero-PortCall module with ONLY ZirType::Function([State(io)] -> [State(io)]):
    // double-consuming Unknown arg rejected, duplicating Unknown result rejected, bad out Int rejected.
    let (mut b, _, r, ps) = mk_fn(
        &mut interner,
        "ho_double_consume",
        &[fn_st.clone(), unk.clone()],
    )?;
    let (_, o1) = b.emit_apply(
        r,
        ApplyTarget::Indirect,
        &[ps[0], ps[1]],
        std::slice::from_ref(&unk),
        sp,
    )?;
    let (_, o2) = b.emit_apply(
        r,
        ApplyTarget::Indirect,
        &[ps[0], ps[1]],
        std::slice::from_ref(&unk),
        sp,
    )?;
    b.set_region_results(r, &[o1[0], o2[0]])?;
    assert_port_reason(b, "more than once");

    let (mut b, _, r, ps) = mk_fn(&mut interner, "ho_dup_out", &[fn_st.clone(), unk.clone()])?;
    let (_, o1) = b.emit_apply(
        r,
        ApplyTarget::Indirect,
        &[ps[0], ps[1]],
        std::slice::from_ref(&unk),
        sp,
    )?;
    b.set_region_results(r, &[o1[0], o1[0]])?;
    assert_port_reason(b, "duplicate");

    let (mut b, _, r, ps) = mk_fn(&mut interner, "ho_bad_in", &[fn_st.clone(), int_f.clone()])?;
    let (_, o1) = b.emit_apply(
        r,
        ApplyTarget::Indirect,
        &[ps[0], ps[1]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[o1[0]])?;
    assert_port_reason(b, "input 0");

    let (mut b, _, r, ps) = mk_fn(&mut interner, "ho_bad_out", &[fn_st.clone(), st_io.clone()])?;
    let (_, o1) = b.emit_apply(
        r,
        ApplyTarget::Indirect,
        &[ps[0], ps[1]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(r, &[o1[0]])?;
    assert_port_reason(b, "state output");

    // 2. C01(1): Union([State(io), Int]) with zero PortCall enters validation and rejects dup/pack.
    let union_st = EdgeFact::typed(ZirType::Union(vec![ZirType::State(p_io), ZirType::Int]));
    let (mut b, _, r, ps) = mk_fn(&mut interner, "union_st_dup", &[union_st])?;
    b.set_region_results(r, &[ps[0], ps[0]])?;
    assert_port_reason(b, "duplicate");

    // Nested compound types (Array/Map/Set/Range/Tuple/Record) carrying State enter linearity cleanly.
    let field_k = interner.intern("s");
    for compound in [
        ZirType::Array(Box::new(ZirType::State(p_io))),
        ZirType::Set(Box::new(ZirType::State(p_io))),
        ZirType::Range(Box::new(ZirType::State(p_io))),
        ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::State(p_io))),
        ZirType::Tuple(vec![ZirType::State(p_io)]),
        ZirType::Record(vec![(field_k, ZirType::State(p_io))]),
    ] {
        let (mut b, _, r, ps) = mk_fn(
            &mut interner,
            "compound_gate",
            &[EdgeFact::typed(compound), st_io.clone()],
        )?;
        b.set_region_results(r, &[ps[0], ps[1]])?;
        validate_module(&b.finish())?;
    }

    // 3. A04 Pt 2: Indirect Apply to statically-identifiable Lambda packing Unknown arg -> MSG_PRIM_PACK.
    let (mut b, _, r, ps) = mk_fn(&mut interner, "ind_lam_pack", std::slice::from_ref(&st_io))?;
    let (lb, lps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])?;
    let (_, tup) = b.emit_prim(lb, PrimOp::TupleMake, &[lps[0], lps[0]], unk.clone(), sp)?;
    b.set_region_results(lb, &[tup])?;
    let (_, lam) = b.emit_lambda(r, lb, 1, 1, &[], unk.clone(), sp)?;
    let (_, o) = b.emit_apply(
        r,
        ApplyTarget::Indirect,
        &[lam, ps[0]],
        std::slice::from_ref(&unk),
        sp,
    )?;
    b.set_region_results(r, &[o[0]])?;
    assert_port_reason(b, "data primitives");

    // 4. Uncalled Lambda typed Function([State(io)] -> [State(io)]) with Int param/result or packing body.
    let (mut b, _, r, _) = mk_fn(&mut interner, "lam_sig_pack", &[])?;
    let (lb, lps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])?;
    let (_, tup) = b.emit_prim(lb, PrimOp::TupleMake, &[lps[0], lps[0]], unk.clone(), sp)?;
    b.set_region_results(lb, &[tup])?;
    let (_, lam) = b.emit_lambda(r, lb, 1, 1, &[], fn_st.clone(), sp)?;
    b.set_region_results(r, &[lam])?;
    assert_port_reason(b, "data primitives");

    let (mut b, _, r, _) = mk_fn(&mut interner, "lam_sig_bad_in", &[])?;
    let (lb, lps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(lb, &[lps[0]])?;
    let (_, lam) = b.emit_lambda(r, lb, 1, 1, &[], fn_st.clone(), sp)?;
    b.set_region_results(r, &[lam])?;
    assert_port_reason(b, "input 0");

    // 5. Lambda returning captured Unknown value called expecting State(io) -> MSG_LAM_CAP.
    let (mut b, _, r, ps) = mk_fn(&mut interner, "lam_cap_smuggle", std::slice::from_ref(&unk))?;
    let (lb, lps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(lb, &[lps[0]])?;
    let (_, lam) = b.emit_lambda(r, lb, 0, 1, &[ps[0]], unk.clone(), sp)?;
    let (_, o) = b.emit_apply(
        r,
        ApplyTarget::Indirect,
        &[lam],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[o[0]])?;
    assert_port_reason(b, "capture");

    // 6. Outer Unknown value becoming State referenced directly in Lambda body -> MSG_LAM_OUTER.
    let (mut b, _, r, ps) = mk_fn(
        &mut interner,
        "lam_outer_unk_st",
        std::slice::from_ref(&st_io),
    )?;
    let (gb, gbp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(gb, &[gbp[0]])?;
    let (_, cond) = b.emit_const(r, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), sp)?;
    let (_, g_unk) = b.emit_gamma(r, cond, &[ps[0]], &[gb], std::slice::from_ref(&unk), sp)?;
    let (lb, _) = b.create_region(RegionKind::Lambda, &[])?;
    b.set_region_results(lb, &[g_unk[0]])?;
    let (_, lam) = b.emit_lambda(r, lb, 0, 1, &[], unk, sp)?;
    b.set_region_results(r, &[lam])?;
    assert_port_reason(b, "captured outer");
    Ok(())
}
