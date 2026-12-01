//! Port-state typing and linear single-consumption validation tests for `zed-zir`.

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PortOp, RegionKind,
    ZirError, ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn port_state_linearity_accepts_mutually_exclusive_branches_theta_lambda_and_else_arms() -> TestRes
{
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let p_io = interner.intern("io");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let mut b = ModuleBuilder::new();
    let (f_g, r_g, p_g) = b.begin_function(
        interner.intern("gamma_ok"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(st_io.clone()),
            ParamSpec::new(int_f),
        ],
        true,
        sp,
    )?;
    b.set_entry(f_g);

    let (b0, b0_p) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(st_io.clone())])?;
    let (_, g0) = b.emit_port_call(
        b0,
        p_io,
        PortOp::Push,
        &[b0_p[0], p_g[2]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(b0, &[g0[0]])?;
    let (b1, b1_p) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(st_io.clone())])?;
    let (_, g1) = b.emit_port_call(
        b1,
        p_io,
        PortOp::Push,
        &[b1_p[0], p_g[2]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(b1, &[g1[0]])?;
    let (_, g_out) = b.emit_gamma(
        r_g,
        p_g[0],
        &[p_g[1]],
        &[b0, b1],
        std::slice::from_ref(&st_io),
        sp,
    )?;

    let (th_r, th_p) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(st_io.clone())])?;
    let (_, c_false) = b.emit_const(th_r, ConstVal::Bool(false), bool_f, sp)?;
    let (_, th_st) = b.emit_port_call(
        th_r,
        p_io,
        PortOp::Push,
        &[th_p[0], p_g[2]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(th_r, &[c_false, th_st[0]])?;
    let (_, th_out) = b.emit_theta(r_g, th_r, &[g_out[0]], std::slice::from_ref(&st_io), sp)?;

    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(st_io.clone())])?;
    let (_, ls) = b.emit_port_call(
        lr,
        p_io,
        PortOp::Push,
        &[lp[0], p_g[2]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(lr, &[ls[0]])?;
    let fn_st_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::State(p_io)],
        results: vec![ZirType::State(p_io)],
    });
    let (_, lv) = b.emit_lambda(r_g, lr, 1, 1, &[], fn_st_f, sp)?;
    let (_, app_out) = b.emit_apply(
        r_g,
        ApplyTarget::Indirect,
        &[lv, th_out[0]],
        std::slice::from_ref(&st_io),
        sp,
    )?;

    let err_a = interner.intern("err_a");
    let (eb, eb_p) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(st_io.clone())])?;
    b.set_region_results(eb, &[eb_p[0]])?;
    let (ea, ea_p) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(err_a)))),
            ParamSpec::new(st_io.clone()),
        ],
    )?;
    let (_, eas) = b.emit_port_call(
        ea,
        p_io,
        PortOp::Push,
        &[ea_p[1], p_g[2]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(ea, &[eas[0]])?;
    let (ed, ed_p) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))),
            ParamSpec::new(st_io.clone()),
        ],
    )?;
    let (_, eds) = b.emit_port_call(
        ed,
        p_io,
        PortOp::Push,
        &[ed_p[1], p_g[2]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(ed, &[eds[0]])?;
    let (_, eh_out) = b.emit_else_handle(
        r_g,
        eb,
        &[ElseArm {
            atom: err_a,
            handler: ea,
        }],
        Some(ed),
        &[app_out[0]],
        &[st_io],
        sp,
    )?;
    b.set_region_results(r_g, &[eh_out[0]])?;
    validate_module(&b.finish())?;
    Ok(())
}

#[test]
fn port_state_validation_rejects_forged_types_and_forked_linear_tokens() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let p_io = interner.intern("io");
    let p_other = interner.intern("other");
    let st_io = EdgeFact::typed(ZirType::State(p_io));
    let st_other = EdgeFact::typed(ZirType::State(p_other));
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // 1. Read(p) given Int in state slot 0.
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("bad_in"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, ro) = b.emit_port_call(
        r,
        p_io,
        PortOp::Read,
        &[ps[0]],
        &[int_f.clone(), st_io.clone()],
        sp,
    )?;
    b.set_region_results(r, &[ro[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));

    // 2. Push(p_io) returning State(p_other) instead of State(p_io).
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("bad_out"),
        &[ParamSpec::new(st_io.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, po) = b.emit_port_call(r, p_io, PortOp::Push, &[ps[0], ps[1]], &[st_other], sp)?;
    b.set_region_results(r, &[po[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));

    // 3. Straight-line fork: Push(p, s, v1); Push(p, s, v2).
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("fork"),
        &[ParamSpec::new(st_io.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, _) = b.emit_port_call(
        r,
        p_io,
        PortOp::Push,
        &[ps[0], ps[1]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    let (_, s2) = b.emit_port_call(
        r,
        p_io,
        PortOp::Push,
        &[ps[0], ps[1]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[s2[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));

    // 4. Theta consuming captured outer state token.
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("th_outer"),
        &[ParamSpec::new(st_io.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?;
    let (_, _) = b.emit_port_call(
        tb,
        p_io,
        PortOp::Push,
        &[ps[0], tp[0]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(tb, &[cf, tp[0]])?;
    let (_, to) = b.emit_theta(r, tb, &[ps[1]], std::slice::from_ref(&int_f), sp)?;
    b.set_region_results(r, &[to[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));

    // 5a. Lambda implicitly capturing outer state token.
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("lam_outer"),
        &[ParamSpec::new(st_io.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, lo) = b.emit_port_call(
        lb,
        p_io,
        PortOp::Push,
        &[ps[0], lp[0]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(lb, &[lo[0]])?;
    let (_, lv) = b.emit_lambda(
        r,
        lb,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::State(p_io)],
        }),
        sp,
    )?;
    b.set_region_results(r, &[lv])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));

    // 5b. Lambda explicitly capturing state token in closure captures.
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("lam_explicit_cap"),
        &[ParamSpec::new(st_io.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (lb, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(st_io.clone())],
    )?;
    let (_, lo) = b.emit_port_call(
        lb,
        p_io,
        PortOp::Push,
        &[lp[1], lp[0]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(lb, &[lo[0]])?;
    let (_, lv) = b.emit_lambda(
        r,
        lb,
        1,
        1,
        &[ps[0]],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::State(p_io)],
        }),
        sp,
    )?;
    b.set_region_results(r, &[lv])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));

    // 6. Returning already-consumed state token.
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("ret_stale"),
        &[ParamSpec::new(st_io.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, _) = b.emit_port_call(
        r,
        p_io,
        PortOp::Push,
        &[ps[0], ps[1]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[ps[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));

    // 7. ElseHandle consuming state in both body and handler arm.
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("eh_fork"),
        &[ParamSpec::new(st_io.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(st_io.clone())])?;
    let (_, ebs) = b.emit_port_call(
        eb,
        p_io,
        PortOp::Push,
        &[ebp[0], ps[1]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(eb, &[ebs[0]])?;
    let (ed, edp) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))),
            ParamSpec::new(st_io.clone()),
        ],
    )?;
    let (_, eds) = b.emit_port_call(
        ed,
        p_io,
        PortOp::Push,
        &[edp[1], ps[1]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(ed, &[eds[0]])?;
    let (_, eho) = b.emit_else_handle(
        r,
        eb,
        &[],
        Some(ed),
        &[ps[0]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[eho[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));

    // 8. Gamma aliased forwarded `[s, s]` both consumed in one branch.
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(
        interner.intern("gamma_alias"),
        &[
            ParamSpec::new(bool_f),
            ParamSpec::new(st_io.clone()),
            ParamSpec::new(int_f),
        ],
        true,
        sp,
    )?;
    let (gb0, gp0) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(st_io.clone()), ParamSpec::new(st_io.clone())],
    )?;
    let (_, _) = b.emit_port_call(
        gb0,
        p_io,
        PortOp::Push,
        &[gp0[0], ps[2]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    let (_, go0) = b.emit_port_call(
        gb0,
        p_io,
        PortOp::Push,
        &[gp0[1], ps[2]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(gb0, &[go0[0]])?;
    let (gb1, gp1) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(st_io.clone()), ParamSpec::new(st_io.clone())],
    )?;
    b.set_region_results(gb1, &[gp1[0]])?;
    let (_, go) = b.emit_gamma(
        r,
        ps[0],
        &[ps[1], ps[1]],
        &[gb0, gb1],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(r, &[go[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));

    // 9. Apply consuming same State token twice (callee performs a real PortCall).
    let mut b = ModuleBuilder::new();
    let (callee_f, cr, cp) = b.begin_function(
        interner.intern("take_st"),
        &[ParamSpec::new(st_io.clone())],
        false,
        sp,
    )?;
    let (_, c0) = b.emit_const(
        cr,
        ConstVal::Int(zed_num::Int::zero()),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, cs) = b.emit_port_call(
        cr,
        p_io,
        PortOp::Push,
        &[cp[0], c0],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    b.set_region_results(cr, &[cs[0]])?;
    let (_, r, ps) = b.begin_function(
        interner.intern("call_twice"),
        &[ParamSpec::new(st_io.clone())],
        true,
        sp,
    )?;
    let (_, _) = b.emit_apply(
        r,
        ApplyTarget::Direct(callee_f),
        &[ps[0]],
        std::slice::from_ref(&st_io),
        sp,
    )?;
    let (_, o2) = b.emit_apply(r, ApplyTarget::Direct(callee_f), &[ps[0]], &[st_io], sp)?;
    b.set_region_results(r, &[o2[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::PortStateViolation { .. })
    ));
    Ok(())
}
